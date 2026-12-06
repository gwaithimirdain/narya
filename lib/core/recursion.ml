open Origin

(* This module implements occurrence analysis of the currently-being-defined constants and metavariables, in order to detect recursive datatypes and classify their recursion.  (It does not check positivity.)  In the future it should also be usable for checking strict positivity of recursive occurrences, by additionally tracking the positions in which occurrences appear (e.g. flipping polarity when the typechecker descends into the domain of a pi-type).

   We build an *occurrence graph*.  Its vertices are "entities", i.e. constants and metavariables whose definitions are (or will be) case trees, and the datatype declarations ("nodes") that are leaves of those case trees.  An entity has an edge to each of its nodes and to each hole that is a leaf of its case tree, and also to each entity occurring anywhere else in its definition (its "loose" occurrences).  A node has an edge to each entity occurring in the argument types of its constructors.  A datatype is recursive if its node lies on a cycle.

   Edges are also classified as direct or indirect.  An occurrence in an argument type of a constructor is *direct* if it is the whole argument type, that type being exactly an instance of the entity; then the constructor takes some fixed number of recursive arguments.  An occurrence anywhere else is *indirect*, such as the one in "sup. (a : A) (f : B a → W)", where the constructor takes a whole B-indexed family of them.  An entity's edges to its own nodes and leaf holes are direct, while its loose occurrences are (for now) all indirect.  A datatype is finitary if all the edges in its strongly connected component are direct, which is enough for it to be matched inside a window whose modality has transparency [`Finitary].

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
module IntMap = Map.Make (Int)

let meta : type mode a b s. (mode, a, b, s) Meta.t -> entity = fun m -> Meta (Wrap m)

(* A datatype declaration, numbered among those that are leaves of the definition of its owner. *)
type node = { owner : entity; index : int }

(* The recursion verdict of a datatype, so far as is known (see Check.recursion_of_node). *)
type known = [ `Nonrecursive | `Direct ]

(* The edges out of a node. *)
type edges = { direct : EntitySet.t; indirect : EntitySet.t }

(* The edges out of an entity, stored with its definition: the edges out of each of its nodes (a node that failed to typecheck is omitted), its leaf holes, and its loose occurrences. *)
type summary = { nodes : edges IntMap.t; leaves : EntitySet.t; loose : EntitySet.t }

let empty_summary = { nodes = IntMap.empty; leaves = EntitySet.empty; loose = EntitySet.empty }

(* Whether an entity has no outgoing edges at all, except to its own nodes, which have none.  Such an entity can't lie on a cycle, so occurrences of it need not be recorded. *)
let is_inert : summary -> bool =
 fun { nodes; leaves; loose } ->
  EntitySet.is_empty loose
  && EntitySet.is_empty leaves
  && IntMap.for_all
       (fun _ { direct; indirect } -> EntitySet.is_empty direct && EntitySet.is_empty indirect)
       nodes

(* When "linking" a marshaled term unpickled from a compiled file, the constants and metavariables in nodes and summaries must have their file autonumbers replaced along with all the others occurring in terms (see Link). *)
let link_entity : (File.t -> File.t) -> entity -> entity =
 fun f -> function
  | Const c -> Const (Constant.remake f c)
  | Meta (Wrap m) -> Meta (Wrap (Meta.remake f m))

let link_set : (File.t -> File.t) -> EntitySet.t -> EntitySet.t =
 fun f s -> EntitySet.map (link_entity f) s

let link_node : (File.t -> File.t) -> node -> node =
 fun f { owner; index } -> { owner = link_entity f owner; index }

let link_summary : (File.t -> File.t) -> summary -> summary =
 fun f { nodes; leaves; loose } ->
  {
    leaves = link_set f leaves;
    nodes =
      IntMap.map
        (fun { direct; indirect } -> { direct = link_set f direct; indirect = link_set f indirect })
        nodes;
    loose = link_set f loose;
  }

(* The occurrences in a term, which we call its "dirt".  While checking, occurrences are not yet classified as direct or indirect, since that depends on where the term ends up.  So we keep track of the entities that occur exactly *once*, unclassified: one of them may turn out to be the head of the whole argument type of a constructor, which is then an instance of it, and that occurrence is direct (see [argument_type]).  All other occurrences are indirect, including a second occurrence of the same entity, since at most one of them can be the head of the type.  Classified direct occurrences only arise in the argument telescope of a constructor. *)
type dirt = { once : EntitySet.t; direct : EntitySet.t; indirect : EntitySet.t }

let clean : dirt = { once = EntitySet.empty; direct = EntitySet.empty; indirect = EntitySet.empty }
let occurrence : entity -> dirt = fun e -> { clean with once = EntitySet.singleton e }

let is_clean : dirt -> bool =
 fun { once; direct; indirect } ->
  EntitySet.is_empty once && EntitySet.is_empty direct && EntitySet.is_empty indirect

let link_dirt : (File.t -> File.t) -> dirt -> dirt =
 fun f { once; direct; indirect } ->
  { once = link_set f once; direct = link_set f direct; indirect = link_set f indirect }

(* Combine the dirts of two parts of a term. *)
let merge : dirt -> dirt -> dirt =
 fun x y ->
  if is_clean x then y
  else if is_clean y then x
  else
    let twice = EntitySet.inter x.once y.once in
    let indirect = EntitySet.union twice (EntitySet.union x.indirect y.indirect) in
    let once = EntitySet.diff (EntitySet.union x.once y.once) indirect in
    { once; direct = EntitySet.union x.direct y.direct; indirect }

(* All the occurrences in a dirt. *)
let all : dirt -> EntitySet.t =
 fun { once; direct; indirect } -> EntitySet.union once (EntitySet.union direct indirect)

(* Classify the dirt of a single constructor argument type, given the entity of which that type is an instance, if any.  If that entity occurs exactly once, that occurrence must be the head of the type, so it is direct; all the other occurrences are indirect. *)
let argument_type : head:entity option -> dirt -> dirt =
 fun ~head d ->
  match head with
  | Some h when EntitySet.mem h d.once ->
      {
        once = EntitySet.empty;
        direct = EntitySet.add h d.direct;
        indirect = EntitySet.union (EntitySet.remove h d.once) d.indirect;
      }
  | _ -> { once = EntitySet.empty; direct = d.direct; indirect = EntitySet.union d.once d.indirect }

(* The edges of a node, given the dirt of its constructor telescopes.  There shouldn't be any unclassified occurrence left, but if there is, it is conservatively indirect. *)
let edges_of_dirt : dirt -> edges =
 fun d -> { direct = d.direct; indirect = EntitySet.union d.once d.indirect }

(* The set of constants currently being defined: those of the current "def" block, or, when solving a hole, those that were being defined when the hole was created.  Only occurrences of these constants are recorded: any other constant was defined by an earlier command, and so can't lie on a cycle with anything being defined now.  Metavariables are always recorded (unless they are inert), since they are all local to the current command or are holes. *)
module BeingDefined = Algaeff.Reader.Make (struct
  type t = unit Constant.Map.t
end)

let () =
  BeingDefined.register_printer (function `Read -> Some "unhandled Recursion.BeingDefined effect")

(* The entity frames record the nodes of each entity whose definition is being checked.  The scopes are a stack of dirt accumulators.  A scope is opened around checking anything whose occurrences we want to know about: the definition of each entity, the argument telescope of each datatype constructor, each argument type in it, and the value of each let binding.  Since these stacks are mutable state confined to a dynamic extent, we implement them as a reader effect holding mutable state.  And we make them speculable so that holes in speculative branches don't persist. *)
type frame = { entity : entity; next : int; nodes : edges IntMap.t; leaves : EntitySet.t }
type stack = { scopes : dirt list; frames : frame list }

module Collector = Algaeff.Reader.Make (struct
  type t = stack Speculable.t
end)

let () =
  Collector.register_printer (function `Read -> Some "unhandled Recursion.Collector effect")

(* Install handlers for both effects.  This is done once at top level with an empty being-defined set; the callers that know a real being-defined set (checking a "def" block, or solving a hole) re-wrap with "run_beingdefined" below. *)
let run : type a. (unit -> a) -> a =
 fun f ->
  BeingDefined.run ~env:Constant.Map.empty @@ fun () ->
  Collector.run ~env:(Speculable.make { scopes = []; frames = [] }) f

let run_beingdefined : type a. unit Constant.Map.t -> (unit -> a) -> a =
 fun beingdefined f -> BeingDefined.run ~env:beingdefined f

let beingdefined () = BeingDefined.read ()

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
let record_const : Constant.t -> unit =
 fun c -> if Constant.Map.mem c (BeingDefined.read ()) then record (occurrence (Const c))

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
  else record (occurrence (meta m))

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

(* Check the definition of an entity, returning the summary of its edges to be stored with it.  The occurrences in it are not recorded in any enclosing scope; the caller decides how to refer to the entity itself. *)
let entity : type a. entity -> (unit -> a) -> a * summary =
 fun e f ->
  let s = Collector.read () in
  Speculable.modify s (fun st ->
      {
        scopes = clean :: st.scopes;
        frames =
          { entity = e; next = 0; nodes = IntMap.empty; leaves = EntitySet.empty } :: st.frames;
      });
  let pop () =
    let st = Speculable.get s in
    match (st.scopes, st.frames) with
    | v :: scopes, frame :: frames ->
        Speculable.set s { scopes; frames };
        { nodes = frame.nodes; leaves = frame.leaves; loose = all v }
    | _ -> empty_summary in
  match f () with
  | result -> (result, pop ())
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

(* Record the edges of a node once its constructors have been checked. *)
let finish_node : node -> edges -> unit =
 fun node edges ->
  let s = Collector.read () in
  Speculable.modify s (fun st ->
      {
        st with
        frames =
          List.map
            (fun frame ->
              if Entity.equal frame.entity node.owner then
                { frame with nodes = IntMap.add node.index edges frame.nodes }
              else frame)
            st.frames;
      })

(* The dirt with which to refer to an entity whose summary is known: none if it is inert. *)
let dirt_of_summary : entity -> summary -> dirt =
 fun e s -> if is_inert s then clean else occurrence e
