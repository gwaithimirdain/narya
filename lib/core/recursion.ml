open Origin

(* This module implements occurrence analysis of the currently-being-defined constants and metavariables in the argument types of datatype constructors, in order to detect recursive datatypes and classify their recursion.  (It does not check positivity.)  In the future it should also be usable for checking strict positivity of recursive occurrences, by additionally tracking the positions in which occurrences appear (e.g. flipping polarity when the typechecker descends into the domain of a pi-type).

   The detection happens *during* typechecking, rather than by a separate traversal of checked terms afterwards: the typechecker records occurrences as it resolves constant references, creates holes, and refers to let-bound variables whose values contained occurrences.  A separate traversal could not be correct, since a checked constructor type contains only a variable reference when it mentions a let-bound value: the occurrences hide in the value of that variable, which lives outside the data node (or behind a metavariable, for case-tree lets). *)

(* The recursion status of a datatype: either it definitely contains no occurrences of anything currently being defined, or it definitely contains one, or that is not yet entirely known because of unsolved holes whose eventual solutions might contain occurrences.  In the unknown case we store the blocking metavariables, so that when they are solved, the verdicts recorded for their solutions can be chased at the point of use (just as evaluation of a term containing metavariables consults their definitions), and also what is known so far, i.e. what the verdict would be if none of those holes contained any occurrences.  The eventual verdict can only be worse than that, since solving holes can only add occurrences.

   Occurrences are also classified as direct or indirect.  An occurrence is *direct* if it is the whole argument type of a constructor, that type being exactly an instance of the datatype (or family of datatypes) being defined; then the constructor takes some fixed number of recursive arguments.  An occurrence anywhere else is *indirect*, such as the one in "sup. (a : A) (f : B a → W)", where the constructor takes a whole B-indexed family of them; so is any occurrence of a different constant in the same mutual block, since that constant could be defined to be anything at all involving this one.  Similarly, if the datatype is only one part of the definition of its constant, such as one branch of a match, then all occurrences are indirect, since an instance of the constant could be a different part of it.  A datatype all of whose occurrences are direct is finitary, which is enough for it to be matched inside a window whose modality has transparency [`Finitary]; [`Direct] records that, and [`Recursive] a datatype with at least one indirect occurrence. *)
type known = [ `Nonrecursive | `Direct ]
type t = [ known | `Recursive | `Unknown of known * Meta.WrapSet.t ]

(* While checking, the occurrences in a term (such as the value of a let binding, an argument type of a constructor, or the solution of a hole) are not yet classified as direct or indirect, since that depends on where the term ends up.  So the verdict of a term, which we call its "dirt", can also be [`Occurrence]: it contains exactly one occurrence that has not yet been classified, which will be direct if the term turns out to be the whole argument type of a constructor and is an instance of the datatype being defined (see [argument_type]).  Two unclassified occurrences, or one together with a classified one, make the term [`Recursive], since at most one of them can be the head of the type.  ([`Direct] in a dirt comes from a datatype defined inside the term, all of whose occurrences are direct.) *)
type partial = [ known | `Occurrence ]
type dirt = [ partial | `Recursive | `Unknown of partial * Meta.WrapSet.t ]

(* Combine the dirts of two parts of a term. *)
let join : partial -> partial -> [ partial | `Recursive ] =
 fun x y ->
  match (x, y) with
  | `Nonrecursive, z | z, `Nonrecursive -> (z :> [ partial | `Recursive ])
  | `Direct, `Direct -> `Direct
  | `Occurrence, (`Occurrence | `Direct) | `Direct, `Occurrence -> `Recursive

let unknown : [ partial | `Recursive ] -> Meta.WrapSet.t -> dirt =
 fun k s ->
  match k with
  | `Recursive -> `Recursive
  | #partial as k -> `Unknown (k, s)

let merge : dirt -> dirt -> dirt =
 fun x y ->
  match (x, y) with
  | `Recursive, _ | _, `Recursive -> `Recursive
  | `Unknown (k, s), `Unknown (l, t) -> unknown (join k l) (Meta.WrapSet.union s t)
  | `Unknown (k, s), (#partial as l) | (#partial as l), `Unknown (k, s) -> unknown (join k l) s
  | (#partial as k), (#partial as l) -> (join k l :> dirt)

(* Add the dirt of the argument telescope of a constructor, all of whose occurrences have been classified by [argument_type], to the verdict of the preceding constructors of a datatype. *)
let add_constructor : t -> dirt -> t =
 fun x y ->
  match merge (x :> dirt) y with
  | (`Nonrecursive | `Direct | `Recursive) as v -> v
  | `Unknown ((#known as k), s) -> `Unknown (k, s)
  (* This shouldn't happen, but an unclassified occurrence is conservatively indirect. *)
  | `Occurrence | `Unknown (`Occurrence, _) -> `Recursive

(* Classify the dirt of a single constructor argument type, given whether that type is exactly an instance of the datatype being defined.  An unclassified occurrence is direct if the type is such an instance, since it must then be the head of the type, and indirect otherwise.  A datatype defined inside the argument type, even one whose own occurrences are direct, contributes an indirect occurrence. *)
let argument_type : instance:bool -> dirt -> t =
 fun ~instance v ->
  let classify : partial -> [ known | `Recursive ] = function
    | `Nonrecursive -> `Nonrecursive
    | `Occurrence -> if instance then `Direct else `Recursive
    | `Direct -> `Recursive in
  match v with
  | `Recursive -> `Recursive
  | #partial as k -> (classify k :> t)
  | `Unknown (k, s) -> (
      match classify k with
      | `Recursive -> `Recursive
      | #known as k -> `Unknown (k, s))

(* Classify the dirt of the output type of a constructor.  The type is an instance of the datatype being defined, so one unclassified occurrence is expected, namely the head of that instance.  Any other occurrence must be in the parameters or indices, and is indirect: a constructor "c. : D (D → D)" is equivalent to one with an argument that is an equality between the index and "D → D". *)
let output_type : dirt -> t = function
  | `Nonrecursive | `Occurrence -> `Nonrecursive
  | `Direct | `Recursive | `Unknown (`Direct, _) -> `Recursive
  | `Unknown ((`Nonrecursive | `Occurrence), s) -> `Unknown (`Nonrecursive, s)

(* The set of constants currently being defined: those of the current "def" block, or, when solving a hole, those that were being defined when the hole was created. *)
module BeingDefined = Algaeff.Reader.Make (struct
  type t = unit Constant.Map.t
end)

let () =
  BeingDefined.register_printer (function `Read -> Some "unhandled Recursion.BeingDefined effect")

(* The collector is a stack of dirt accumulators for nested scopes.  A scope is opened around checking anything whose occurrences we want to know about: the argument telescope of each datatype constructor, each argument type in it, the value of each let or letrec binding, and the solution of a hole.  We make this speculable so that recursive occurrences in discarded speculations don't persist. *)
type stack = dirt list Speculable.t

let collector : stack = Speculable.make []

(* Install handlers for the beingdefined effect.  This is done once at top level with an empty being-defined set, and again later from callers that know a real being-defined set (checking a "def" block, or solving a hole). *)
let run : type a. ?beingdefined:unit Constant.Map.t -> (unit -> a) -> a =
 fun ?(beingdefined = Constant.Map.empty) f -> BeingDefined.run ~env:beingdefined f

let beingdefined () = BeingDefined.read ()

(* Record dirt into the innermost active scope, if any. *)
let record : dirt -> unit =
 fun v ->
  Speculable.modify collector (function
    | [] -> []
    | top :: rest -> merge v top :: rest)

(* Called by the typechecker when it resolves a reference to a constant.  The occurrence is unclassified, since only the caller checking a constructor's argument type knows whether that type is an instance of that datatype (see [argument_type]). *)
let record_const : Constant.t -> unit =
 fun c -> if Constant.Map.mem c (BeingDefined.read ()) then record `Occurrence

(* Called by the typechecker when it creates a hole. *)
let record_hole : type mode a b s. (mode, a, b, s) Meta.t -> unit =
 fun m -> record (`Unknown (`Nonrecursive, Meta.WrapSet.singleton (Wrap m)))

(* Run a callback in a new scope, returning its result along with the dirt of that scope.  If [merge] (the default), the dirt is also merged into the enclosing scope, since anything containing occurrences is itself something containing occurrences; otherwise the caller adjusts it first, e.g. with [argument_type], and records the result itself.  We pop the scope even if the callback raises (e.g. a fatal error that will be caught and recovered from by Reporter.try_with, as when accumulating errors in the constructors of a datatype), to keep the stack balanced. *)
let scope : type a. ?merge:bool -> (unit -> a) -> a * dirt =
 fun ?(merge = true) f ->
  Speculable.modify collector (fun frames -> `Nonrecursive :: frames);
  let pop () =
    match Speculable.get collector with
    | v :: rest ->
        Speculable.set collector rest;
        if merge then record v;
        v
    | [] -> `Nonrecursive in
  match f () with
  | result -> (result, pop ())
  | exception e ->
      let _ = pop () in
      raise e
