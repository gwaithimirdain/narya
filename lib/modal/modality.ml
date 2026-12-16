open Bwd
open Asai.Range
open Util
open Dim
open Signatures
module StringMap = Map.Make (String)

type ('a, 'm, 'b) gen = PK : 'a Mode.t * int * 'b Mode.t -> ('a, unit, 'b) gen

(* How transparent a modality is, i.e. what can be matched against inside a window annotated with it.  [`Any] allows any datatype, [`Finitary] one whose recursive occurrences are all direct, so that each constructor has only a fixed number of recursive arguments, [`Nonrecursive] one with no recursive constructors at all, [`Singleton] one that in addition has only a single constructor, and [`None] nothing at all.  The values are thus linearly ordered, and the transparency of a composite modality is the minimum of those of its generating factors.  In particular the identity, being the empty composite, is [`Any], which is also what the typechecker special-cases it as. *)
type transparency = [ `None | `Singleton | `Nonrecursive | `Finitary | `Any ]

let string_of_transparency : transparency -> string = function
  | `None -> "none"
  | `Singleton -> "singleton"
  | `Nonrecursive -> "nonrecursive"
  | `Finitary -> "finitary"
  | `Any -> "any"

let transparency_of_string : string -> transparency option = function
  | "none" -> Some `None
  | "singleton" -> Some `Singleton
  | "nonrecursive" -> Some `Nonrecursive
  | "finitary" -> Some `Finitary
  | "any" -> Some `Any
  | _ -> None

let transparency_rank : transparency -> int = function
  | `None -> 0
  | `Singleton -> 1
  | `Nonrecursive -> 2
  | `Finitary -> 3
  | `Any -> 4

let min_transparency (x : transparency) (y : transparency) : transparency =
  if transparency_rank x <= transparency_rank y then x else y

module Gen = struct
  module Obj = Mode

  type ('src, 'morphism, 'tgt) t = ('src, 'morphism, 'tgt) gen
  type all_wrapped = Wrap : ('src, 'morphism, 'tgt) gen -> all_wrapped

  let src : type src gen tgt. (src, gen, tgt) t -> src Obj.t = fun (PK (a, _, _)) -> a
  let tgt : type src gen tgt. (src, gen, tgt) t -> tgt Obj.t = fun (PK (_, _, b)) -> b

  let compare : type a1 m1 b1 a2 m2 b2.
      (a1, m1, b1) t -> (a2, m2, b2) t -> (a1 * m1 * b1, a2 * m2 * b2) Eq.compare =
   fun (PK (a1, i, b1)) (PK (a2, j, b2)) ->
    match (Mode.compare a1 a2, Mode.compare b1 b2, i = j) with
    | Eq, Eq, true -> Eq
    | _ -> Neq

  let name : type src gen tgt. (src, gen, tgt) t -> string =
   fun (PK (_, i, _)) -> (Gennames.current ()).modalities.(i)

  (* The index of a generator, for specifying it as renameable in Gennames.slots. *)
  let slot : type src gen tgt. (src, gen, tgt) t -> int = fun (PK (_, i, _)) -> i

  (* This and the other registries of generators are restored if installing a mode theory fails, forgetting the generators it generated.  Their default names are in Gennames.Defaults. *)
  let nonparametric : D.wrapped Dynarray.t = Rollback.dynarray (Dynarray.create ())

  (* The transparency of each generating modality: its generator's default, unless the user overrides it. *)
  let transparencies : transparency Dynarray.t = Rollback.dynarray (Dynarray.create ())

  let transparency : type src gen tgt. (src, gen, tgt) t -> transparency =
   fun (PK (_, i, _)) -> Dynarray.get transparencies i

  let src_uniq : type a1 m b1 a2 b2. (a1, m, b1) t -> (a2, m, b2) t -> (a1, a2) Eq.t =
   fun m n ->
    match compare m n with
    | Eq -> Eq
    | Neq -> failwith "src_uniq"

  let tgt_uniq : type a1 m b1 a2 b2. (a1, m, b1) t -> (a2, m, b2) t -> (b1, b2) Eq.t =
   fun m n ->
    match compare m n with
    | Eq -> Eq
    | Neq -> failwith "src_uniq"

  (* All the generators, by index. *)
  let all : all_wrapped Dynarray.t = Rollback.dynarray (Dynarray.create ())

  (* The generators with a given name, among the names in force, in order of generation.  There may be several, but no two of them share a source or a target. *)
  let of_name (name : string) : all_wrapped list =
    List.map (Dynarray.get all)
      (Option.value ~default:[] (StringMap.find_opt name (Gennames.current ()).modality_index))

  module Gen = struct
    type nonrec ('a, 'm, 'b) t = ('a, 'm, 'b) t
  end

  module Map = struct
    module Key = Gen

    module Make (F : Fam4) = struct
      module Key = Key
      module F = F
      module IntMap = Map.Make (Int)

      module Tgt = struct
        type (_, _) t = Wrap : ('b, 'src, unit, 'tgt) F.t IntMap.t -> ('b * 'src, 'tgt) t
      end

      module TgtMap = Mode.Map.Make (Tgt)

      module Src = struct
        type ('b, 'src) t = ('b * 'src) TgtMap.t
      end

      module SrcMap = Mode.Map.Make (Src)

      type 'a t = 'a SrcMap.t

      let empty : type b. b t = SrcMap.empty

      open Monad.Ops (Monad.Maybe)

      let find_opt : type src g tgt b. (src, g, tgt) Key.t -> b t -> (b, src, g, tgt) F.t option =
       fun (PK (a, i, b)) m ->
        let* srcmap = SrcMap.find_opt a m in
        let* (Wrap tgtmap) = TgtMap.find_opt b srcmap in
        IntMap.find_opt i tgtmap

      let add : type src g tgt b. (src, g, tgt) Key.t -> (b, src, g, tgt) F.t -> b t -> b t =
       fun (PK (a, i, b)) x m ->
        SrcMap.update a
          (fun y ->
            Some
              (TgtMap.update b
                 (fun z ->
                   Some
                     (Wrap
                        (IntMap.add i x
                           (match z with
                           | Some (Wrap m) -> m
                           | None -> IntMap.empty))))
                 (Option.value y ~default:TgtMap.empty)))
          m

      let update : type src g tgt b.
          (src, g, tgt) Key.t ->
          ((b, src, g, tgt) F.t option -> (b, src, g, tgt) F.t option) ->
          b t ->
          b t =
       fun (PK (a, i, b)) f m ->
        SrcMap.update a
          (fun y ->
            Some
              (TgtMap.update b
                 (fun z ->
                   Some
                     (Wrap
                        (IntMap.update i f
                           (match z with
                           | Some (Wrap m) -> m
                           | None -> IntMap.empty))))
                 (Option.value y ~default:TgtMap.empty)))
          m

      let remove : type src g tgt b. (src, g, tgt) Key.t -> b t -> b t =
       fun (PK (a, i, b)) m ->
        SrcMap.update a
          (function
            | Some y ->
                Some
                  (TgtMap.update b
                     (function
                       | Some (Wrap z) -> Some (Wrap (IntMap.remove i z))
                       | None -> None)
                     y)
            | None -> None)
          m

      type 'a mapper = {
        map :
          'src 'g 'tgt.
          ('src, 'g, 'tgt) Key.t -> ('a, 'src, 'g, 'tgt) F.t -> ('a, 'src, 'g, 'tgt) F.t;
      }

      let map : type a. a mapper -> a t -> a t =
       fun mapper m ->
        SrcMap.map
          {
            map =
              (fun a y ->
                TgtMap.map
                  {
                    map =
                      (fun b -> function
                        | Wrap z -> Wrap (IntMap.mapi (fun i x -> mapper.map (PK (a, i, b)) x) z));
                  }
                  y);
          }
          m

      type 'a iterator = {
        it : 'src 'g 'tgt. ('src, 'g, 'tgt) Key.t -> ('a, 'src, 'g, 'tgt) F.t -> unit;
      }

      let iter : type a. a iterator -> a t -> unit =
       fun iterator m ->
        SrcMap.iter
          {
            it =
              (fun a y ->
                TgtMap.iter
                  {
                    it =
                      (fun b -> function
                        | Wrap z -> IntMap.iter (fun i x -> iterator.it (PK (a, i, b)) x) z);
                  }
                  y);
          }
          m
    end
  end

  module MapCheck : MAP3_MAKER with module Key = Gen = Map
end

module type Generator = sig
  type src
  type tgt

  val src : src Mode.t
  val tgt : tgt Mode.t

  (* The default name of the generator. *)
  val name : string

  (* The default transparency of this generator.  It may depend on other options, such as whether parametricity is internal, so a mode theory should only compute it once those are set, i.e. when the theory is installed. *)
  val transparency : transparency

  (* Which directions this generator forbids parametricity in *)
  type nonparametric

  val nonparametric : nonparametric D.t
end

module type Generated = sig
  module G : Generator

  type t

  val modality : (G.src, t, G.tgt) gen
end

module Generate (G : Generator) = struct
  type t = unit

  let modality : (G.src, t, G.tgt) gen = PK (G.src, Dynarray.length Gen.all, G.tgt)

  let () =
    Dynarray.add_last Gennames.Defaults.modalities G.name;
    Dynarray.add_last Gen.nonparametric (Wrap G.nonparametric);
    Dynarray.add_last Gen.transparencies G.transparency;
    Dynarray.add_last Gen.all (Wrap modality : Gen.all_wrapped)
end

let gen_slot = Gen.slot

type ('src, 'tgt) gen_wrapped = Wrap : ('src, 'morphism, 'tgt) Gen.t -> ('src, 'tgt) gen_wrapped

module Modality = Path.Make (Gen)
include Modality
module Map = Path.Map (Gen) (Mode.Map) (Gen.Map)

(* The ways of writing a modality as a prefix (applied first) followed by a rest, with the evidence that they compose to it, from the empty prefix to the whole modality. *)
type (_, _, _) split =
  | Split : ('a, 'p, 'x) t * ('x, 'r, 'b) t * ('a, 'p, 'x, 'r, 'b, 'm) comp -> ('a, 'm, 'b) split

let rec splits : type a m b. (a, m, b) t -> (a, m, b) split list =
 fun m ->
  match m with
  | Path (Zero, _) -> [ Split (m, m, Zero) ]
  | Path (Suc (inner, g), b) ->
      Split (id (Gen.src g), m, Zero)
      :: List.map
           (fun (Split (p, r, ev)) -> Split (suc p g, r, Suc (ev, g)))
           (splits (Path (inner, b)))

let compare_id : type x m y. (x, m, y) t -> (m * y, x id * x) Eq.compare =
 fun m ->
  match compare m (id (src m)) with
  | Eq -> Eq
  | Neq -> Neq

module type Theory = sig
  val tangible : ('a, 'm, 'b) t -> bool

  (* Reduce a modality to an isomorphic normal form.  This is what transparency is computed from, so that a generating factor which the theory's isomorphisms cancel doesn't restrict what can be matched under the composite. *)
  val normalize : ('a, 'm, 'b) t -> ('a, 'b) wrapped
end

(* By default, all modalities are tangible, and none of them reduce: a theory with nontrivial isomorphisms between composites overrides [normalize] with its own. *)
let theory : (module Theory) ref =
  Rollback.ref
    (module struct
      let tangible _ = true
      let normalize : type a m b. (a, m, b) t -> (a, b) wrapped = fun m -> Modality.Wrap m
    end : Theory)

let choose_theory (t : (module Theory)) = theory := t

let tangible m =
  let module T = (val !theory) in
  T.tangible m

(* Apply the user's overrides, from an "option modal" command, of the default transparencies of the installed mode theory's generating modalities.  They are keyed by the index of the generator (see [Gen.slot]); the caller translates the names that the user writes. *)
let override_transparencies (overrides : (int * transparency) list) : unit =
  List.iter (fun (i, t) -> Dynarray.set Gen.transparencies i t) overrides

(* The indices of the generating modalities with a given name, among some names. *)
let gen_indices (names : Gennames.t) (name : string) : int list =
  Option.value ~default:[] (StringMap.find_opt name names.modality_index)

(* The names that some names give to two generating modalities sharing a source or a target, which couldn't then be told apart when resolving a modality name, which is done knowing either its source or its target (see [of_name_tgt] and [of_name_src]). *)
let conflicting_names (names : Gennames.t) : string list =
  let has_duplicates xs = List.compare_lengths (List.sort_uniq Int.compare xs) xs <> 0 in
  StringMap.fold
    (fun name is acc ->
      let modes =
        List.map
          (fun i ->
            let (Gen.Wrap (PK (a, _, b))) = Dynarray.get Gen.all i in
            (Mode.slot a, Mode.slot b))
          is in
      if has_duplicates (List.map fst modes) || has_duplicates (List.map snd modes) then name :: acc
      else acc)
    names.modality_index []
  |> List.rev

(* The name of a generating modality, by index, among some names, qualified by its source and target modes if those names give the same name to another generating modality. *)
let qualified_gen_name (names : Gennames.t) (i : int) : string =
  let name = names.modalities.(i) in
  match gen_indices names name with
  | [ _ ] -> name
  | _ ->
      let (Wrap g) = Dynarray.get Gen.all i in
      let (PK (a, _, b)) = g in
      Printf.sprintf "(%s : %s → %s)" name names.modes.(Mode.slot a) names.modes.(Mode.slot b)

(* The transparency of a composite modality is the minimum of those of its generating factors, taken after normalizing it. *)
let rec transparency_of_normal : type a m b. (a, m, b) t -> transparency = function
  | Path (Zero, _) -> `Any
  | Path (Suc (ms, g), mode) ->
      min_transparency (Gen.transparency g) (transparency_of_normal (Path (ms, mode)))

let transparency : type a m b. (a, m, b) t -> transparency =
 fun m ->
  let module T = (val !theory) in
  let (Modality.Wrap m) = T.normalize m in
  transparency_of_normal m

(* Whether the generating modality names in force are all single characters, so that composites are written with them run together. *)
let one_char () = (Gennames.current ()).one_char

module Cube (F : Fam3) = struct
  module Parent = struct
    type ('a, 'm, 'b) modality_t = ('a, 'm, 'b) t
  end

  open Parent

  type (_, _, _, _) t =
    | Modal :
        ('dom, 'modality, 'mode) modality_t * ('n, ('dom, 'a, 'b) F.t) Dim.CubeOf.t
        -> ('n, 'mode, 'a, 'b) t
end

(* String names.  A modality is named by a string list of generator names.  Note that the empty list therefore represents the identity modality at *any* mode, so to convert such a name to a modality we need either the source or the target mode given.  Moreover, if one_char is true, then all generators are a single unicode character, and any strings that are longer than that are split into characters. *)

let rec name_bwd : type a m b. (a, m, b) t -> string Bwd.t = function
  | Path (Zero, _) -> Emp
  | Path (Suc (Zero, g), _) -> Snoc (Emp, Gen.name g)
  | Path (Suc ((Suc (_, _) as gs), g), mode) -> Snoc (name_bwd (Path (gs, mode)), Gen.name g)

(* The generators of a modality, by index (see [Gen.slot]), in the same order as their names. *)
let gen_slots : type a m b. (a, m, b) t -> int list =
 fun m ->
  let rec go : type a m b. int list -> (a, m, b) t -> int list =
   fun acc -> function
     | Path (Zero, _) -> acc
     | Path (Suc (gs, g), mode) -> go (Gen.slot g :: acc) (Path (gs, mode)) in
  go [] m

let name : type a m b. (a, m, b) t -> string list =
 fun m ->
  let names = name_bwd m in
  match (one_char (), names) with
  | true, Snoc _ -> [ Bwd.fold_right (fun x y -> x ^ y) names "" ]
  | _ -> Bwd.to_list names

(* Split a name into the names of its generators, which, if all generators are single characters, may have been run together. *)
let split_names cs =
  if one_char () then
    List.flatten (List.map (fun x -> List.map (locate_opt x.loc) (Unicode.split_utf8 x.value)) cs)
  else cs

let split_names_unloc cs = if one_char () then List.flatten (List.map Unicode.split_utf8 cs) else cs

(* Whether two modality names are the same, once split into generators. *)
let equal_names (m1 : string located list) (m2 : string located list) : bool =
  try
    List.for_all2
      (fun (x : _ located) (y : _ located) -> x.value = y.value)
      (split_names m1) (split_names m2)
  with Invalid_argument _ -> false

let equal_names_unloc (m1 : string list) (m2 : string list) : bool =
  try List.for_all2 (fun x y -> x = y) (split_names_unloc m1) (split_names_unloc m2)
  with Invalid_argument _ -> false

(* A modality name is resolved knowing its target, generator by generator starting from the target side, or knowing its source, starting from the source side.  Either way, at each step we know the mode that the next generator must start or end at, which picks out at most one of the generators with its name.  If none of them does, we report the modes that they do start or end at. *)
let of_name_tgt : type a.
    a Mode.t ->
    string located list ->
    ( a src_wrapped,
      [ `Not_found of string located
      | `Wrong_tgt of Mode.wrapped list * string located * Mode.wrapped ] )
    result =
 fun mode cs ->
  let rec go (m : a src_wrapped) = function
    | [] -> Ok m
    | c :: cs -> (
        let (Wrap m) = m in
        let rec find : Gen.all_wrapped list -> a src_wrapped option = function
          | [] -> None
          | Wrap n :: ns -> (
              match Mode.compare (Gen.tgt n) (src m) with
              | Eq -> Some (Wrap (suc m n))
              | Neq -> find ns) in
        match Gen.of_name c.value with
        | [] -> Error (`Not_found c)
        | ns -> (
            match find ns with
            | Some m -> go m cs
            | None ->
                Error
                  (`Wrong_tgt
                     (List.map (fun (Gen.Wrap n) -> Mode.Wrap (Gen.tgt n)) ns, c, Mode.Wrap (src m)))
            )) in
  go (Wrap (id mode)) (split_names cs)

let rec of_name_src_bwd : type a.
    string located Bwd.t ->
    a Mode.t ->
    ( a tgt_wrapped,
      [ `Not_found of string located
      | `Wrong_src of Mode.wrapped list * string located * Mode.wrapped ] )
    result =
 fun cs mode ->
  match cs with
  | Emp -> Ok (Wrap (id mode))
  | Snoc (cs, c) -> (
      let rec find :
          Gen.all_wrapped list ->
          ( a tgt_wrapped,
            [ `Not_found of string located
            | `Wrong_src of Mode.wrapped list * string located * Mode.wrapped ] )
          result
          option = function
        | [] -> None
        | Wrap n :: ns -> (
            match Mode.compare (Gen.src n) mode with
            | Eq -> (
                match of_name_src_bwd cs (Gen.tgt n) with
                | Ok (Wrap m) -> Some (Ok (Wrap (suc m n) : a tgt_wrapped))
                | Error e -> Some (Error e))
            | Neq -> find ns) in
      match Gen.of_name c.value with
      | [] -> Error (`Not_found c)
      | ns -> (
          match find ns with
          | Some res -> res
          | None ->
              Error
                (`Wrong_src (List.map (fun (Gen.Wrap n) -> Mode.Wrap (Gen.src n)) ns, c, Wrap mode))
          ))

let of_name_src : type a.
    string located list ->
    a Mode.t ->
    ( a tgt_wrapped,
      [ `Not_found of string located
      | `Wrong_src of Mode.wrapped list * string located * Mode.wrapped ] )
    result =
 fun cs mode -> of_name_src_bwd (Bwd.of_list (split_names cs)) mode

(* The modalities that a modality name could denote, when neither its source nor its target is known, as lists of their generators by index (see [gen_slot]).  This identifies a modality independently of the names in force, so that a name written in one source can be recognized in another source that names the generators differently.  Since several generators can have the same name, there may be several such modalities (but at most one with any given source or target); we return those whose generators compose, in order of their generators' generation.  If the name has no generators, it denotes an identity modality at every mode, which we represent by a single empty list. *)
let gen_slots_of_names (cs : string located list) :
    (int list list, [ `Not_found of string located | `Noncomposing ]) result =
  (* We go from the target side, keeping each possible modality so far by its generators and the source of the last of them, which the next generator must end at. *)
  let rec go (acc : (Mode.wrapped option * int Bwd.t) list) = function
    | [] -> Ok (List.map (fun (_, slots) -> Bwd.to_list slots) acc)
    | (c : string located) :: cs -> (
        match Gen.of_name c.value with
        | [] -> Error (`Not_found c)
        | gs -> (
            let composes src (Gen.Wrap g) =
              match src with
              | None -> true
              | Some (Mode.Wrap a) -> (
                  match Mode.compare a (Gen.tgt g) with
                  | Eq -> true
                  | Neq -> false) in
            let acc =
              List.concat_map
                (fun (src, slots) ->
                  List.filter_map
                    (fun (Gen.Wrap g as wg) ->
                      if composes src wg then
                        Some (Some (Mode.Wrap (Gen.src g)), Snoc (slots, Gen.slot g))
                      else None)
                    gs)
                acc in
            match acc with
            | [] -> Error `Noncomposing
            | _ -> go acc cs)) in
  go [ (None, Emp) ] (split_names cs)

(* The names in force of the generators with given indices. *)
let names_of_gen_slots (slots : int list) : string list =
  let names = (Gennames.current ()).modalities in
  List.map (fun i -> names.(i)) slots

let to_string : type a m b. (a, m, b) t -> string =
 fun m ->
  match name m with
  | [] -> "id"
  | ms -> String.concat (if one_char () then "" else " ") ms

let compare_name : type x m y.
    string located list ->
    (x, m, y) t ->
    ( unit,
      [ `Unequal of y src_wrapped
      | `Not_found of string located
      | `Wrong_tgt of Mode.wrapped list * string located * Mode.wrapped ] )
    result =
 fun name m ->
  match of_name_tgt (tgt m) name with
  | Error e ->
      Error (e :> [ `Unequal of y src_wrapped | `Not_found of string located | `Wrong_tgt of _ ])
  | Ok (Wrap n) -> (
      match compare m n with
      | Eq -> Ok ()
      | Neq -> Error (`Unequal (Wrap n)))

(* Nonparametric modalities *)

(* A modality is nonparametric for a direction if *any* of the generators in it are.  That is, nonparametric modalities are both a sieve and a cosieve.  Since we represent nonparametricity by a word of directions, i.e. a dimension, this means nonparametricity is a functor from the category of modalities to the one-object category of dimensions, determined by its action on generators. *)

module BD = Category.OneObject (D)

module Nonparam_gen = struct
  module Dom = Gen
  module Cod = BD

  module Obj = struct
    module Dom = Mode
    module Cod = Unitcomparable

    type (_, _) t = To_unit : 'a Mode.t -> ('a, unit) t

    let dom : type a u. (a, u) t -> a Mode.t = fun (To_unit x) -> x
    let cod : type a u. (a, u) t -> u Unitcomparable.t = fun (To_unit _) -> Unit

    type _ exists = Exists : ('a, 'x) t -> 'a exists

    let exists x = Exists (To_unit x)

    let uniq : type a x1 x2. (a, x1) t -> (a, x2) t -> (x1, x2) Eq.t =
     fun (To_unit _) (To_unit _) -> Eq
  end

  type (_, _, _, _, _, _) t =
    | Nonparametric : ('x, 'm, 'y) Gen.t * 'e D.t -> ('x, 'm, 'y, unit, 'e, unit) t

  let dom : type x m y u e v. (x, m, y, u, e, v) t -> (x, m, y) Gen.t =
   fun (Nonparametric (m, _)) -> m

  let cod : type x m y u e v. (x, m, y, u, e, v) t -> (u, e, v) BD.t =
   fun (Nonparametric (_, e)) -> BD.Loop e

  let src : type x m y u e v. (x, m, y, u, e, v) t -> (x, u) Obj.t =
   fun (Nonparametric (m, _)) -> Obj.To_unit (Gen.src m)

  let tgt : type x m y u e v. (x, m, y, u, e, v) t -> (y, v) Obj.t =
   fun (Nonparametric (m, _)) -> Obj.To_unit (Gen.tgt m)

  type (_, _, _) exists = Exists : ('a, 'm, 'b, 'x, 'n, 'y) t -> ('a, 'm, 'b) exists

  let exists : type x m y. (x, m, y) Gen.t -> (x, m, y) exists =
   fun (PK (_, g, _) as m) ->
    let (Wrap e) = Dynarray.get Gen.nonparametric g in
    Exists (Nonparametric (m, e))

  let uniq : type x m y u1 e1 v1 u2 e2 v2.
      (x, m, y, u1, e1, v1) t -> (x, m, y, u2, e2, v2) t -> (u1 * e1 * v1, u2 * e2 * v2) Eq.t =
   fun (Nonparametric (_, e1)) (Nonparametric (_, e2)) ->
    match D.compare e1 e2 with
    | Eq -> Eq
    | Neq -> failwith "modality claimed to have two different nonparametricities"
end

module Nonparametric = Path.Hom (Gen) (BD) (Nonparam_gen)

type (_, _, _, _, _) filter_dim =
  | Filter :
      ('x, 'm, 'y, unit, 'e, unit) Nonparametric.t * ('e, 'a, 'b) except
      -> ('x, 'm, 'y, 'a, 'b) filter_dim

type (_, _, _, _) has_filter =
  | Has_filter : ('x, 'm, 'y, 'a, 'b) filter_dim -> ('x, 'm, 'y, 'b) has_filter

let filter : type x m y b. (x, m, y) t -> b D.t -> (x, m, y, b) has_filter =
 fun m b ->
  let (Exists e) = Nonparametric.exists m in
  let (Loop d) = Nonparametric.cod e in
  let (Except ex) = except_dirs d b in
  Has_filter (Filter (e, ex))

let filter_uniq : type x m y b a1 a2.
    (x, m, y, a1, b) filter_dim -> (x, m, y, a2, b) filter_dim -> (a1, a2) Eq.t =
 fun (Filter (m1, e1)) (Filter (m2, e2)) ->
  let Eq = Nonparametric.uniq m1 m2 in
  let Eq = except_uniq e1 e2 in
  Eq

(* A filter_dim is by a particular modality, which determines its source and target modes; so two filter_dims by the same modality (or a filter_dim and a modality) have the same source and target.  This is needed to recover modes that have been bound existentially elsewhere (e.g. in Plusmap.uninsert) before they can be compared with filter_uniq. *)
let filter_dim_modes : type x m y a b x2 y2.
    (x, m, y, a, b) filter_dim -> (x2, m, y2) t -> (x, x2) Eq.t * (y, y2) Eq.t =
 fun (Filter (n, _)) mu ->
  let d = Nonparametric.dom n in
  (src_uniq d mu, tgt_uniq d mu)

let filter_modality : type x m y a b. (x, m, y, a, b) filter_dim -> (x, m, y) t =
 fun (Filter (e, _)) -> Nonparametric.dom e

let filtered b (Filter (_, e)) = excepted e b

let filter_id : type mode a. mode Mode.t -> a D.t -> (mode, mode id, mode, a, a) filter_dim =
 fun mode a -> Filter (Nonparametric.id (To_unit mode), except_nothing a)

let eq_of_filter_id : type mode a b. (mode, mode id, mode, a, b) filter_dim -> (a, b) Eq.t =
 fun (Filter (p, ex)) ->
  let (Loop p) = Nonparametric.cod p in
  match D.compare_zero p with
  | Zero -> eq_of_except_nothing ex
  | Pos _ -> failwith "eq_of_filter_id"

let filter_zero : type x m y. (x, m, y) t -> (x, m, y, D.zero, D.zero) filter_dim =
 fun m ->
  let (Exists e) = Nonparametric.exists m in
  let (Loop _) = Nonparametric.cod e in
  Filter (e, except_zero)

let filter_plus : type x m y a b c d ac bd.
    (a, c, ac) D.plus ->
    (b, d, bd) D.plus ->
    (x, m, y, a, b) filter_dim ->
    (x, m, y, c, d) filter_dim ->
    (x, m, y, ac, bd) filter_dim =
 fun ac bd (Filter (e1, eab)) (Filter (e2, ecd)) ->
  let Eq = Nonparametric.uniq e1 e2 in
  Filter (e1, except_plus ac bd eab ecd)

type (_, _, _, _, _, _) filter_of_plus =
  | Filter_of_plus :
      ('a, 'c, 'ac) D.plus * ('x, 'm, 'y, 'a, 'b) filter_dim * ('x, 'm, 'y, 'c, 'd) filter_dim
      -> ('x, 'm, 'y, 'b, 'd, 'ac) filter_of_plus

let filter_of_plus : type x m y b d ac bd.
    (b, d, bd) D.plus -> (x, m, y, ac, bd) filter_dim -> (x, m, y, b, d, ac) filter_of_plus =
 fun bd (Filter (e, eacbd)) ->
  let (Except_of_plus (ac, eab, ecd)) = except_of_plus bd eacbd in
  Filter_of_plus (ac, Filter (e, eab), Filter (e, ecd))

type (_, _, _, _, _) filter_sface =
  | Filter_sface :
      ('d, 'a) sface * ('x, 'm, 'y, 'd, 'c) filter_dim
      -> ('x, 'm, 'y, 'a, 'c) filter_sface

let filter_sface : type x m y a b c.
    (x, m, y, a, b) filter_dim -> (c, b) sface -> (x, m, y, a, c) filter_sface =
 fun (Filter (e, ex)) s ->
  let (Except_sface (s, ex)) = except_sface ex s in
  Filter_sface (s, Filter (e, ex))

type (_, _, _, _, _) filter_deg =
  | Filter_deg : ('d, 'a) deg * ('x, 'm, 'y, 'd, 'c) filter_dim -> ('x, 'm, 'y, 'a, 'c) filter_deg

let filter_deg : type x m y a b c.
    (x, m, y, a, b) filter_dim -> (c, b) deg -> (x, m, y, a, c) filter_deg =
 fun (Filter (e, ex)) s ->
  let (Loop p) = Nonparametric.cod e in
  let (Except_deg (s, ex)) = except_deg p ex s in
  Filter_deg (s, Filter (e, ex))

type (_, _, _, _, _) filter_op =
  | Filter_op : ('d, 'a) op * ('x, 'm, 'y, 'd, 'c) filter_dim -> ('x, 'm, 'y, 'a, 'c) filter_op

let filter_op : type x m y a b c.
    (x, m, y, a, b) filter_dim -> (c, b) op -> (x, m, y, a, c) filter_op =
 fun filt (Op (fa, s)) ->
  let (Filter_sface (fa, filt)) = filter_sface filt fa in
  let (Filter_deg (s, filt)) = filter_deg filt s in
  Filter_op (Op (fa, s), filt)

type (_, _, _, _, _) filter_perm =
  | Filter_perm :
      ('d, 'a) perm * ('x, 'm, 'y, 'd, 'c) filter_dim
      -> ('x, 'm, 'y, 'a, 'c) filter_perm

let filter_perm : type x m y a b c.
    (x, m, y, a, b) filter_dim -> (c, b) perm -> (x, m, y, a, c) filter_perm =
 fun (Filter (e, ex)) s ->
  let (Loop p) = Nonparametric.cod e in
  let (Except_perm (s, ex)) = except_perm p ex s in
  Filter_perm (s, Filter (e, ex))

type (_, _, _, _, _) pface_filter =
  | Pface_filter :
      ('x, 'm, 'y, 'c, 'd) filter_dim * ('d, 'b) pface
      -> ('x, 'm, 'y, 'b, 'c) pface_filter

let pface_filter : type x m y a b c.
    b D.t -> (c, a) pface -> (x, m, y, a, b) filter_dim -> (x, m, y, b, c) pface_filter =
 fun b s (Filter (e, ex)) ->
  let (Pface_except (ex, s)) = pface_except b s ex in
  Pface_filter (Filter (e, ex), s)

let deg_of_filter : type x m y a b. b D.t -> (x, m, y, a, b) filter_dim -> (b, a) deg =
 fun b (Filter (_, ex)) -> deg_of_except b ex

(* A filter is "trivial" at a dimension if the modality doesn't actually remove any directions there, i.e. the filtered dimension equals the outer dimension.  This decides whether a modal field is present (projectable, and required/allowed in a tuple) at a given dimension: it is present exactly when its modality's filter is trivial there.  We detect triviality by checking whether the degeneracy from the outer to the filtered dimension is the identity, which also yields the type-level equality of the two dimensions. *)
let filter_is_trivial : type x m y a b. b D.t -> (x, m, y, a, b) filter_dim -> (a, b) Eq.t option =
 fun b filt ->
  match is_id_deg (deg_of_filter b filt) with
  | Some Eq -> Some Eq
  | None -> None

let sface_of_filter : type x m y a b. b D.t -> (x, m, y, a, b) filter_dim -> (a, b) opt_sface =
 fun b (Filter (_, ex)) -> sface_of_except b ex

let filter_comp : type x y z m n nm a b c.
    (x, m, y, n, z, nm) comp ->
    (y, n, z, b, c) filter_dim ->
    (x, m, y, a, b) filter_dim ->
    (x, nm, z, a, c) filter_dim =
 fun n_m (Filter (f_n, ex_n)) (Filter (f_m, ex_m)) ->
  let (Comp (f_nm, Loopcomp n_m)) = Nonparametric.comp f_m f_n n_m in
  Filter (f_nm, except_comp n_m ex_m ex_n)
