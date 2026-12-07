open Origin

(* This module implements occurrence analysis of the currently-being-defined constants and metavariables, in order to detect recursive datatypes and classify their recursion.  (It does not check positivity.)  In the future it should also be usable for checking strict positivity of recursive occurrences, by additionally tracking the positions in which occurrences appear (e.g. flipping polarity when the typechecker descends into the domain of a pi-type).

   We build an *occurrence graph*.  Its vertices are "entities", i.e. constants and metavariables whose definitions are (or will be) case trees, and the datatype declarations ("nodes") that are leaves of those case trees.  An entity has an edge to each of its nodes and to each hole that is a leaf of its case tree, and also to each occurrence anywhere else in its definition.  A node has an edge to each occurrence in the argument types of its constructors.  A datatype is recursive if its node lies on a cycle.

   An occurrence of an entity, such as "T true." for a constant T defined by a match on a boolean argument, may be an instance of one particular node of it, here the datatype in the branch for "true.".  Then the edge goes to that node, rather than to the whole entity.  Since that can only be known once the entity has been defined, we resolve occurrences to nodes at the end of the command that defines it, by evaluating the occurrence and unfolding the result to a datatype.  Until then (and if the evaluation is stuck, as for "T b" with b a variable), the edge goes to the whole entity, meaning all of its nodes and all of its other edges.  Unfolding also looks through other definitions, e.g. an occurrence of "F" where F is defined to be a datatype D is an instance of the node of D.

   Edges are also classified as direct, positive, negative, or unknown (see [cls]).  An occurrence in an argument type of a constructor is *direct* if it is the whole argument type, that type being exactly an instance of the entity; then the constructor takes some fixed number of recursive arguments.  It is *positive* if it is strictly positive but not direct, such as the one in "sup. (a : A) (f : B a → W)", where the constructor takes a whole B-indexed family of them; *negative* if it is in the domain of a function-type; and *unknown* elsewhere.  Similarly, an occurrence in the definition of an entity is direct if it is a whole leaf of its case tree, that leaf being exactly an instance of the entity that occurs (e.g. "F ≔ D", or a hole solved with "D"), and is classified like one in a constructor argument type if it is inside a function-type in such a leaf; an entity's edges to its own nodes and leaf holes are also direct.  A datatype is finitary if all the edges in its strongly connected component are direct, which is enough for it to be matched inside a window whose modality has transparency [`Finitary].  It is strictly positive if its component has no negative edges (see Check.check_positivity).  Codatatypes and record types are nodes too, with edges to the occurrences in their field types; a record type must not lie on a cycle of record types alone.

   The detection happens *during* typechecking, rather than by a separate traversal of checked terms afterwards: the typechecker records occurrences as it resolves constant references, creates holes, and refers to let-bound variables whose values contained occurrences.  A separate traversal could not be correct, since a checked constructor type contains only a variable reference when it mentions a let-bound value: the occurrences hide in the value of that variable, which lives outside the data node.  When an entity has been checked, its edges are stored with its definition in Global, so that the graph can be traversed whenever a verdict is needed (see Check.recursion_of_node), just as evaluation consults the definitions of constants and metavariables.  In particular, an unsolved hole is an entity that has no stored edges yet, and so is a constant whose definition is still being checked; a datatype that can reach such an entity has a verdict that is not yet known. *)

type entity = Const of Constant.t | Meta of Meta.wrapped

module Entity = struct
  type t = entity

  let compare (x : t) (y : t) : int =
    match (x, y) with
    | Const x, Const y -> Constant.Constant.compare x y
    | Const _, Meta _ -> -1
    | Meta _, Const _ -> 1
    | Meta x, Meta y -> Meta.Wrapped.compare x y

  let equal x y = compare x y = 0
end

module EntitySet = Set.Make (Entity)
module EntityMap = Map.Make (Entity)
module IntMap = Map.Make (Int)
module IntSet = Set.Make (Int)

let meta : type mode a b s. (mode, a, b, s) Meta.t -> entity = fun m -> Meta (Wrap m)

(* A datatype declaration, numbered among those that are leaves of the definition of its owner. *)
type node = { owner : entity; index : int }

let compare_node x y =
  let c = Entity.compare x.owner y.owner in
  if c = 0 then Int.compare x.index y.index else c

(* The target of an edge: a whole entity, or one of its nodes. *)
type target = Whole of entity | Node of node

module Target = struct
  type t = target

  let compare x y =
    match (x, y) with
    | Whole x, Whole y -> Entity.compare x y
    | Whole _, Node _ -> -1
    | Node _, Whole _ -> 1
    | Node x, Node y -> compare_node x y
end

module TargetSet = Set.Make (Target)

(* The recursion verdict of a datatype, so far as is known (see Check.recursion_of_node). *)
type known = [ `Nonrecursive | `Direct ]

(* The class of an edge or occurrence.  An occurrence in an argument type of a constructor is *direct* if it is the whole argument type, that type being exactly an instance of the entity that occurs; then the constructor takes some fixed number of recursive arguments.  It is *positive* if it is strictly positive but not direct, i.e. the codomain of a function-type that is otherwise direct or positive (such as "f : B a → W"), so that the constructor takes a whole family of recursive arguments.  It is *negative* if it is not strictly positive, being in the domain of a function-type.  And it is *unknown* if it is anywhere else, such as in an argument of another type family (which might or might not be positive in that argument) or in an index; we can't classify these without further analysis.  The same classes apply to an occurrence in a leaf of the case tree of an entity, and to the edges in the occurrence graph. *)
type cls = Direct | Positive | Negative | Unknown

(* The edges out of a node or an entity, by class. *)
type edges = {
  direct : TargetSet.t;
  positive : TargetSet.t;
  negative : TargetSet.t;
  unknown : TargetSet.t;
}

let no_edges =
  {
    direct = TargetSet.empty;
    positive = TargetSet.empty;
    negative = TargetSet.empty;
    unknown = TargetSet.empty;
  }

let add_edge : cls -> target -> edges -> edges =
 fun cls t e ->
  match cls with
  | Direct -> { e with direct = TargetSet.add t e.direct }
  | Positive -> { e with positive = TargetSet.add t e.positive }
  | Negative -> { e with negative = TargetSet.add t e.negative }
  | Unknown -> { e with unknown = TargetSet.add t e.unknown }

let edge_list : edges -> (target * cls) list =
 fun { direct; positive; negative; unknown } ->
  let add cls s acc = TargetSet.fold (fun t acc -> (t, cls) :: acc) s acc in
  add Direct direct (add Positive positive (add Negative negative (add Unknown unknown [])))

let has_no_edges : edges -> bool = fun e -> edge_list e = []

(* The edges out of an entity, stored with its definition: the edges out of each of its nodes (a node that failed to typecheck is omitted), and the edges out of the entity itself other than those to its own nodes (which are direct and implicit).  We also remember which of its nodes are record types (with eta), since these can't be recursive by themselves (see Check.check_positivity). *)
type summary = { nodes : edges IntMap.t; records : IntSet.t; edges : edges }

let empty_summary = { nodes = IntMap.empty; records = IntSet.empty; edges = no_edges }

(* Whether an entity has no outgoing edges at all, except to its own nodes, which have none.  Such an entity can't lie on a cycle, so occurrences of it need not be recorded. *)
let is_inert : summary -> bool =
 fun { nodes; records = _; edges } ->
  has_no_edges edges && IntMap.for_all (fun _ e -> has_no_edges e) nodes

(* When "linking" a marshaled term unpickled from a compiled file, the constants and metavariables in nodes and summaries must have their file autonumbers replaced along with all the others occurring in terms (see Link). *)
let link_entity : (File.t -> File.t) -> entity -> entity =
 fun f -> function
  | Const c -> Const (Constant.remake f c)
  | Meta (Wrap m) -> Meta (Wrap (Meta.remake f m))

let link_node : (File.t -> File.t) -> node -> node =
 fun f { owner; index } -> { owner = link_entity f owner; index }

let link_targets : (File.t -> File.t) -> TargetSet.t -> TargetSet.t =
 fun f s ->
  TargetSet.map
    (function
      | Whole e -> Whole (link_entity f e)
      | Node n -> Node (link_node f n))
    s

let link_edges : (File.t -> File.t) -> edges -> edges =
 fun f { direct; positive; negative; unknown } ->
  {
    direct = link_targets f direct;
    positive = link_targets f positive;
    negative = link_targets f negative;
    unknown = link_targets f unknown;
  }

let link_summary : (File.t -> File.t) -> summary -> summary =
 fun f { nodes; records; edges } ->
  { nodes = IntMap.map (link_edges f) nodes; records; edges = link_edges f edges }

(* An occurrence of an entity, with its location, and a way to find out, once it has been defined, which node (if any) the occurrence is an instance of.  A "bare" occurrence has no such way, and its target is the whole entity.  An occurrence at the head of an application is first recorded on its own, with a way to resolve it that doesn't know the arguments; we remember that it can be replaced by one that does (see [resolve_head]). *)
type occurrence = {
  entity : entity;
  loc : Asai.Range.t option;
  resolve : (unit -> node option) option;
  headless : bool;
}

let bare : entity -> occurrence =
 fun entity -> { entity; loc = Reporter.get_loc (); resolve = None; headless = false }

(* The occurrences in a term, which we call its "dirt".  While checking, occurrences are not classified until we reach a point that determines their class, such as an argument type of a constructor or the domain or codomain of a function-type.  We keep track of the entities that occur exactly *once*, unclassified: one of them may turn out to be the head of the type at such a point, which is then an instance of it (see [classify]).  An entity that occurs twice before being classified can't be the head, so both occurrences are unknown. *)
type dirt = { once : occurrence EntityMap.t; classified : (cls * occurrence) list }

let clean : dirt = { once = EntityMap.empty; classified = [] }
let occurrence : occurrence -> dirt = fun o -> { clean with once = EntityMap.singleton o.entity o }
let is_clean : dirt -> bool = fun { once; classified } -> EntityMap.is_empty once && classified = []

let values : occurrence EntityMap.t -> occurrence list =
 fun m -> EntityMap.fold (fun _ o acc -> o :: acc) m []

let has_once : dirt -> bool = fun d -> not (EntityMap.is_empty d.once)

(* The entity of a dirt consisting of exactly one occurrence, if it is so. *)
let single : dirt -> entity option =
 fun { once; classified } ->
  match (EntityMap.bindings once, classified) with
  | [ (e, _) ], [] -> Some e
  | _ -> None

(* Combine the dirts of two parts of a term. *)
let merge : dirt -> dirt -> dirt =
 fun x y ->
  if is_clean x then y
  else if is_clean y then x
  else
    let once, classified =
      EntityMap.fold
        (fun e o (once, classified) ->
          match EntityMap.find_opt e once with
          | Some o' -> (EntityMap.remove e once, (Unknown, o) :: (Unknown, o') :: classified)
          | None -> (EntityMap.add e o once, classified))
        y.once
        (x.once, x.classified @ y.classified) in
    { once; classified }

(* Classify the unclassified occurrences in a type, given the entity of which that type is an instance, if any.  If that entity occurs exactly once unclassified, that occurrence must be the head of the type (since the head is not inside any classified part, such as a function-type), so it gets the class [top]; all other unclassified occurrences are unknown.  Then we reclassify the previously classified ones with [f]. *)
let classify : head:entity option -> top:cls -> (cls -> cls) -> dirt -> dirt =
 fun ~head ~top f d ->
  let classified = List.map (fun (c, o) -> (f c, o)) d.classified in
  let once, classified =
    match head with
    | Some h -> (
        match EntityMap.find_opt h d.once with
        | Some o -> (EntityMap.remove h d.once, (top, o) :: classified)
        | None -> (d.once, classified))
    | None -> (d.once, classified) in
  {
    once = EntityMap.empty;
    classified = List.map (fun o -> (Unknown, o)) (values once) @ classified;
  }

(* Classify the dirt of a single constructor argument type.  If it is exactly an instance of an entity, that occurrence is direct.  We classify a leaf of a case tree in the same way: if it is exactly an instance of an entity, then so is the entity whose case tree it is a leaf of, and the occurrence is a direct edge out of the latter.  (Whether it is an instance is a matter of its syntactic head, after evaluating away let-bindings, not of what it unfolds to; e.g. in a leaf "G D" with "G A ≔ A" the occurrence of D is unknown.) *)
let argument_type : head:entity option -> dirt -> dirt =
 fun ~head d -> classify ~head ~top:Direct Fun.id d

(* Classify the dirt of the codomain of a function-type: its head is strictly positive, and so is anything strictly positive in it. *)
let codomain : head:entity option -> dirt -> dirt =
 fun ~head d ->
  classify ~head ~top:Positive
    (function
      | Direct -> Positive
      | c -> c)
    d

(* Classify the dirt of the domain of a function-type: its head, and anything strictly positive in it, is negative.  (A negative occurrence in the domain is positive, but not strictly positive, so it is still negative; while an unknown occurrence remains unknown.) *)
let domain : head:entity option -> dirt -> dirt =
 fun ~head d ->
  classify ~head ~top:Negative
    (function
      | Direct | Positive | Negative -> Negative
      | Unknown -> Unknown)
    d

(* Give the occurrence of an entity at the head of an application a way to resolve it, namely by evaluating the whole application.  It was recorded when the head was synthesized; if the entity occurs more than once, we don't know which one is the head, but it doesn't matter which such occurrence of the entity we choose, since they all have the same way to resolve. *)
let resolve_head : entity -> (unit -> node option) -> dirt -> dirt =
 fun e r d ->
  let resolved o = { o with resolve = Some r; headless = false } in
  match EntityMap.find_opt e d.once with
  | Some ({ headless = true; _ } as o) -> { d with once = EntityMap.add e (resolved o) d.once }
  | _ ->
      let rec go = function
        | [] -> None
        | (c, ({ entity; headless = true; _ } as o)) :: rest when Entity.equal entity e ->
            Some ((c, resolved o) :: rest)
        | o :: rest -> Option.map (fun rest -> o :: rest) (go rest) in
      Option.fold ~none:d ~some:(fun classified -> { d with classified }) (go d.classified)

(* The edges before resolution, given the dirt of the constructor telescopes of a node, or of the definition of an entity.  Any occurrence that is still unclassified is unknown. *)
type raw_edges = (cls * occurrence) list

let raw_edges : dirt -> raw_edges =
 fun d -> List.map (fun o -> (Unknown, o)) (values d.once) @ d.classified

(* The edges out of an entity before resolution: its leaf holes, which are direct, and the occurrences in the rest of its definition. *)
type raw_summary = {
  raw_nodes : raw_edges IntMap.t;
  raw_records : IntSet.t;
  raw_leaves : EntitySet.t;
  raw_edges : raw_edges;
}

(* A located edge, for reporting errors: its source, target, class, and the location of the occurrence it comes from. *)
type located = { source : target; target : target; cls : cls; loc : Asai.Range.t option }

(* Compute a summary from a raw one, given a way to find the target of each occurrence, and also the located edges. *)
let summarize : entity -> (occurrence -> target) -> raw_summary -> summary * located list =
 fun e target { raw_nodes; raw_records; raw_leaves; raw_edges } ->
  let located = ref [] in
  let edges source raw =
    List.fold_left
      (fun acc (cls, o) ->
        let t = target o in
        located := { source; target = t; cls; loc = o.loc } :: !located;
        add_edge cls t acc)
      no_edges raw in
  let nodes = IntMap.mapi (fun index raw -> edges (Node { owner = e; index }) raw) raw_nodes in
  let edges = edges (Whole e) raw_edges in
  let edges = EntitySet.fold (fun l -> add_edge Direct (Whole l)) raw_leaves edges in
  ({ nodes; records = raw_records; edges }, !located)

(* The target of an occurrence, unresolved or resolved. *)
let unresolved : occurrence -> target = fun o -> Whole o.entity

let resolved : occurrence -> target =
 fun o ->
  match o.resolve with
  | None -> Whole o.entity
  | Some r -> (
      match r () with
      | Some n -> Node n
      | None -> Whole o.entity)

(* The set of constants currently being defined: those of the current "def" block, or, when solving a hole, those that were being defined when the hole was created.  Only occurrences of these constants are recorded: any other constant was defined by an earlier command, and so can't lie on a cycle with anything being defined now.  Metavariables are always recorded (unless they are inert), since they are all local to the current command or are holes. *)
module BeingDefined = Algaeff.Reader.Make (struct
  type t = unit Constant.Map.t
end)

let () =
  BeingDefined.register_printer (function `Read -> Some "unhandled Recursion.BeingDefined effect")

(* The entity frames record the nodes of each entity whose definition is being checked.  The scopes are a stack of dirt accumulators.  A scope is opened around checking anything whose occurrences we want to know about: the definition of each entity, the argument telescope of each datatype constructor, each argument type in it, and the value of each let binding.  The pending list, if any, collects the raw summaries of the entities checked so far in the current command, to be resolved at its end.  Since these are mutable state confined to a dynamic extent, we implement them as a reader effect holding mutable state.  And we make them speculable so that holes in speculative branches don't persist. *)
type frame = {
  entity : entity;
  next : int;
  nodes : raw_edges IntMap.t;
  records : IntSet.t;
  leaves : EntitySet.t;
}

type stack = {
  scopes : dirt list;
  frames : frame list;
  pending : (entity * raw_summary) list option;
}

module Collector = Algaeff.Reader.Make (struct
  type t = stack Speculable.t
end)

let () =
  Collector.register_printer (function `Read -> Some "unhandled Recursion.Collector effect")

(* Install handlers for both effects.  This is done once at top level with an empty being-defined set; the callers that know a real being-defined set (checking a "def" block, or solving a hole) re-wrap with "run_beingdefined" below. *)
let run : type a. (unit -> a) -> a =
 fun f ->
  BeingDefined.run ~env:Constant.Map.empty @@ fun () ->
  Collector.run ~env:(Speculable.make { scopes = []; frames = []; pending = None }) f

let run_beingdefined : type a. unit Constant.Map.t -> (unit -> a) -> a =
 fun beingdefined f -> BeingDefined.run ~env:beingdefined f

let beingdefined () = BeingDefined.read ()
let is_beingdefined : Constant.t -> bool = fun c -> Constant.Map.mem c (BeingDefined.read ())

(* Record dirt into the innermost active scope, if any. *)
let record : dirt -> unit =
 fun v ->
  if not (is_clean v) then
    let s = Collector.read () in
    Speculable.modify s (fun st ->
        match st.scopes with
        | [] -> st
        | top :: rest -> { st with scopes = merge v top :: rest })

(* Called by the typechecker when it resolves a reference to a constant. *)
let record_const : Constant.t -> (unit -> node option) -> unit =
 fun c r ->
  if is_beingdefined c then
    record
      (occurrence
         { entity = Const c; loc = Reporter.get_loc (); resolve = Some r; headless = true })

(* Called by the typechecker when it creates a hole.  A hole in a case tree is a leaf of the entity being checked; otherwise it is an occurrence like any other. *)
let record_hole : type mode a b s. leaf:bool -> (mode, a, b, s) Meta.t -> unit =
 fun ~leaf m ->
  if leaf then
    let s = Collector.read () in
    Speculable.modify s (fun st ->
        match st.frames with
        | [] -> st
        | frame :: frames ->
            {
              st with
              frames = { frame with leaves = EntitySet.add (meta m) frame.leaves } :: frames;
            })
  else record (occurrence (bare (meta m)))

(* Run a callback in a new scope, returning its result along with the dirt of that scope.  The dirt is *not* merged into the enclosing scope: the caller decides what to do with it, such as remembering it as the dirt of a let-bound variable, to be recorded when that variable is used, or classifying it with [argument_type] and recording the result.  We pop the scope even if the callback raises (e.g. a fatal error that will be caught and recovered from by Reporter.try_with, as when accumulating errors in the constructors of a datatype), to keep the stack balanced. *)
let scope : type a. (unit -> a) -> a * dirt =
 fun f ->
  let s = Collector.read () in
  Speculable.modify s (fun st -> { st with scopes = clean :: st.scopes });
  let pop () =
    let st = Speculable.get s in
    match st.scopes with
    | v :: scopes ->
        Speculable.set s { st with scopes };
        v
    | [] -> clean in
  match f () with
  | result -> (result, pop ())
  | exception e ->
      let _ = pop () in
      raise e

(* Check the definition of an entity, returning the summary of its edges to be stored with it.  The occurrences in it are not resolved yet; if we are inside [with_resolution], they will be resolved at its end.  The occurrences in it are not recorded in any enclosing scope; the caller decides how to refer to the entity itself. *)
let entity : type a. entity -> (unit -> a) -> a * summary =
 fun e f ->
  let s = Collector.read () in
  Speculable.modify s (fun st ->
      {
        st with
        scopes = clean :: st.scopes;
        frames =
          {
            entity = e;
            next = 0;
            nodes = IntMap.empty;
            records = IntSet.empty;
            leaves = EntitySet.empty;
          }
          :: st.frames;
      });
  let pop () =
    let st = Speculable.get s in
    match (st.scopes, st.frames) with
    | v :: scopes, frame :: frames ->
        let raw =
          {
            raw_nodes = frame.nodes;
            raw_records = frame.records;
            raw_leaves = frame.leaves;
            raw_edges = raw_edges v;
          } in
        let pending = Option.map (fun p -> (e, raw) :: p) st.pending in
        Speculable.set s { scopes; frames; pending };
        fst (summarize e unresolved raw)
    | _ -> empty_summary in
  match f () with
  | result -> (result, pop ())
  | exception e ->
      let _ = pop () in
      raise e

(* Run a callback that checks some definitions, returning also a function to resolve their occurrences, to be called once the definitions are stored.  It returns the resulting summaries for the caller to store, and the located edges for reporting errors. *)
let with_resolution : type a. (unit -> a) -> a * (unit -> (entity * summary) list * located list) =
 fun f ->
  let s = Collector.read () in
  let old = (Speculable.get s).pending in
  Speculable.modify s (fun st -> { st with pending = Some [] });
  let pop () =
    let st = Speculable.get s in
    Speculable.set s { st with pending = old };
    Option.value st.pending ~default:[] in
  match f () with
  | result ->
      let pending = pop () in
      ( result,
        fun () ->
          List.fold_left
            (fun (summaries, located) (e, raw) ->
              let summary, l = summarize e resolved raw in
              ((e, summary) :: summaries, l @ located))
            ([], []) pending )
  | exception e ->
      let _ = pop () in
      raise e

(* Allocate a new node for a datatype declaration that is a leaf of the entity currently being checked. *)
let new_node () : node =
  let s = Collector.read () in
  let st = Speculable.get s in
  match st.frames with
  | frame :: frames ->
      Speculable.set s { st with frames = { frame with next = frame.next + 1 } :: frames };
      { owner = frame.entity; index = frame.next }
  | [] -> Reporter.fatal (Anomaly "datatype outside of any definition")

(* Record the edges of a node once its constructors or fields have been checked, and whether it is a record type. *)
let finish_node : ?record:bool -> node -> dirt -> unit =
 fun ?(record = false) node d ->
  let s = Collector.read () in
  Speculable.modify s (fun st ->
      {
        st with
        frames =
          List.map
            (fun frame ->
              if Entity.equal frame.entity node.owner then
                {
                  frame with
                  nodes = IntMap.add node.index (raw_edges d) frame.nodes;
                  records = (if record then IntSet.add node.index frame.records else frame.records);
                }
              else frame)
            st.frames;
      })

(* The dirt with which to refer to an entity whose summary is known: none if it is inert. *)
let dirt_of_summary : occurrence -> summary -> dirt =
 fun o s -> if is_inert s then clean else occurrence o
