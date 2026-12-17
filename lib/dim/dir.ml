open Util

(* Directions of parametricity are the generators of the free monoid of dimensions (see D).

   There is one static direction, that of higher observational type theory, whose generator is a constructor of its own type.  This means that code specific to it, like the fibrancy fields, can be typed statically, that its arity is known statically, and that its generator is the same value in every run, so that data containing it can be marshaled (in particular, the bootstrapped fibrancy data).

   The other directions are declared by the user as the type theory is installed.  We want the caller to be able to add new types to the type family Dir.t dynamically, but (as for Modal.Mode) generative functors and extensible variants don't play well with Marshal.  So instead each of them is distinguished by an integer, and their types are all the same internally, but we pretend that they are different behind an abstraction barrier: outside this module, a user direction is only available as an existential (see [wrapped]), so each abstract type is inhabited by at most one direction.  The type of a user direction does, however, record its arity, so that the arity of a direction is determined by its type (see [len]). *)

(* These constructors are never used: the types exist only to be distinct from each other, and (for pk) injective. *)
type hott = Hott_t [@@warning "-37"]
type 'l pk = Pk_t of 'l [@@warning "-37"]

type _ t =
  | Hott : hott t
  (* The 'l is the arity, which is the length of the N.t. *)
  | PK : int * 'l N.t -> 'l pk t

type wrapped = Wrap : 'g t -> wrapped

let hott : hott t = Hott

let compare : type a b. a t -> b t -> (a, b) Eq.compare =
 fun a b ->
  match (a, b) with
  | Hott, Hott -> Eq
  | PK (i, l1), PK (j, l2) -> (
      if i <> j then Neq
      else
        (* Two user directions with the same index always have the same arity. *)
        match N.compare l1 l2 with
        | Eq -> Eq
        | Neq -> Neq)
  | Hott, PK _ | PK _, Hott -> Neq

let compare_dir = compare

(* Apartness witnesses for Signatures.Decidable.  Those involving the static direction can be refuted by the type-checker; those between two user directions can't be, since internally all user directions of the same arity have the same type.  But outside this module each user direction has its own abstract type, so a witness of apartness between two user directions with the *same* type can't be constructed. *)
type (_, _) apart =
  | Hott_pk : (hott, 'l pk) apart
  | Pk_hott : ('l pk, hott) apart
  | Pk_pk : int * int -> ('l1 pk, 'l2 pk) apart

type (_, _) decision =
  | Same : ('g, 'g) decision
  | Distinct : ('g1, 'g2) apart -> ('g1, 'g2) decision

let decide : type a b. a t -> b t -> (a, b) decision =
 fun a b ->
  match (a, b) with
  | Hott, Hott -> Same
  | PK (i, l1), PK (j, l2) -> (
      if i <> j then Distinct (Pk_pk (i, j))
      else
        match N.compare l1 l2 with
        | Eq -> Same
        | Neq -> Distinct (Pk_pk (i, j)))
  | Hott, PK _ -> Distinct Hott_pk
  | PK _, Hott -> Distinct Pk_hott

let apart_irrefl : type g. (g, g) apart -> Empty.t = function
  | Pk_pk (i, j) ->
      (* This is unreachable as long as each abstract type outside this module is inhabited by at most one direction: the trusted invariant of the phantom-type design, the same one Modal.Mode relies on.  We can't call Reporter here (it's in Core), so we fail with an exception that the top level reports as an anomaly. *)
      failwith (Printf.sprintf "Anomaly: directions %d and %d are apart but have the same type" i j)
  | _ -> .

(* ********** Arities ********** *)

(* ('g, 'l) len says that the direction 'g has arity 'l.  Since the arity is determined by the type, two of these for the same direction have the same arity, statically. *)
type (_, _) len = Hott_len : (hott, N.two) len | Pk_len : int * 'l N.t -> ('l pk, 'l) len
type _ has_len = Len : ('g, 'l) len -> 'g has_len

let hott_len : (hott, N.two) len = Hott_len

let len_of : type g. g t -> g has_len = function
  | Hott -> Len Hott_len
  | PK (i, l) -> Len (Pk_len (i, l))

let uniq : type g l1 l2. (g, l1) len -> (g, l2) len -> (l1, l2) Eq.t =
 fun l1 l2 ->
  match (l1, l2) with
  | Hott_len, Hott_len -> Eq
  | Pk_len _, Pk_len _ -> Eq

let len_out : type g l. (g, l) len -> l N.t = function
  | Hott_len -> N.two
  | Pk_len (_, l) -> l

let len_dir : type g l. (g, l) len -> g t = function
  | Hott_len -> Hott
  | Pk_len (i, l) -> PK (i, l)

(* ********** The declared directions ********** *)

(* The data the user specifies about a direction: its letter, its reflexivity names (the term-level one, then the type-level one, then the function-level one, any of which may be absent), whether it is internal, and whether the mode theory is discrete in it. *)
type data = { letter : char; names : string list; internal : bool; discrete : bool }

let hott_data = { letter = 'e'; names = [ "refl"; "Id"; "ap" ]; internal = true; discrete = false }

module Data = struct
  (* The user directions, indexed by their integers.  Restored if installing the type theory fails. *)
  let user : (wrapped * data) Dynarray.t = Rollback.dynarray (Dynarray.create ())

  (* Whether the static direction is active, and if so whether higher observational type theory is (see [hott_mode]).  TODO(multidirection, Phase 3): the static direction will always be active. *)
  let hott_mode : [ `Off | `Bootstrap | `On ] ref = Rollback.ref `Off
end

(* When bootstrapping the fibrancy data of higher observational type theory (see lib/hott/bootstrap.ml), its direction must be the static one, since the resulting data is marshaled and loaded in other runs, but its fibrancy isn't available yet, since that is what we are defining.  The bootstrapper sets this flag to request that. *)
let bootstrapping : bool ref = ref false

(* Declare the directions of the type theory: whether the static direction is active (and if so whether its fibrancy is), and the user directions with their arities.  This replaces any previous declaration, so it must be done before anything depends on the directions. *)
let set ~(hott : [ `Off | `Bootstrap | `On ]) (dirs : (data * int) list) =
  Dynarray.clear Data.user;
  Data.hott_mode := hott;
  List.iteri
    (fun i (d, arity) ->
      let (Plus_something l) = N.plus_of_int arity in
      Dynarray.add_last Data.user (Wrap (PK (i, Nat l)), d))
    dirs

let data : type g. g t -> data = function
  | Hott -> hott_data
  | PK (i, _) -> snd (Dynarray.get Data.user i)

let letter d = (data d).letter
let names d = (data d).names
let internal d = (data d).internal
let discrete d = (data d).discrete

(* All the active directions, the static one first. *)
let all () : wrapped list =
  (match !Data.hott_mode with
    | `Off -> []
    | `Bootstrap | `On -> [ Wrap Hott ])
  @ List.map fst (Dynarray.to_list Data.user)

(* Whether higher observational type theory, with its fibrancy, is active. *)
let hott_on () =
  match !Data.hott_mode with
  | `On -> true
  | `Off | `Bootstrap -> false

let of_letter (c : char) : wrapped option = List.find_opt (fun (Wrap d) -> letter d = c) (all ())

(* TODO(multidirection, Phase 2): the parser still converts strings denoting faces and degeneracies, which don't mention the directions of their positions, into typed operators, and so needs to know what directions those positions have.  Until that is done at typechecking time, there is only ever one active direction, which this returns. *)
let unique () : wrapped =
  match all () with
  | [ d ] -> d
  | _ -> failwith "Anomaly: expected exactly one direction of parametricity"

let key : type g. g t -> int = function
  | Hott -> -1
  | PK (i, _) -> i

(* A map whose keys are directions. *)
module Map = struct
  module Key = struct
    type nonrec 'g t = 'g t
  end

  module Make (F : Signatures.Fam2) = struct
    module Internal = Stdlib.Map.Make (Int)

    type 'b entry = Entry : 'g Key.t * ('b, 'g) F.t -> 'b entry
    type 'b t = 'b entry Internal.t

    let empty : type b. b t = Internal.empty

    let find_opt : type g b. g Key.t -> b t -> (b, g) F.t option =
     fun g m ->
      match Internal.find_opt (key g) m with
      | None -> None
      | Some (Entry (g', x)) -> (
          match compare_dir g' g with
          | Eq -> Some x
          | Neq -> None)

    let add : type g b. g Key.t -> (b, g) F.t -> b t -> b t =
     fun g x m -> Internal.add (key g) (Entry (g, x)) m

    let update : type g b. g Key.t -> ((b, g) F.t option -> (b, g) F.t option) -> b t -> b t =
     fun g f m ->
      match f (find_opt g m) with
      | None -> Internal.remove (key g) m
      | Some x -> Internal.add (key g) (Entry (g, x)) m

    let remove : type g b. g Key.t -> b t -> b t = fun g m -> Internal.remove (key g) m

    type 'a mapper = { map : 'g. 'g Key.t -> ('a, 'g) F.t -> ('a, 'g) F.t }

    let map : type a. a mapper -> a t -> a t =
     fun f m -> Internal.map (fun (Entry (g, x)) -> Entry (g, f.map g x)) m

    type 'a iterator = { it : 'g. 'g Key.t -> ('a, 'g) F.t -> unit }

    let iter : type a. a iterator -> a t -> unit =
     fun f m -> Internal.iter (fun _ (Entry (g, x)) -> f.it g x) m
  end
end
