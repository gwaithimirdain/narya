open Asai.Range
open Util
open Dim
module StringMap = Map.Make (String)

type ('a, 'm, 'n, 'b) gen =
  | PK : ('a, 'm, 'b) Modality.t * int * ('a, 'n, 'b) Modality.t -> ('a, 'm, 'n, 'b) gen

module Gen = struct
  type ('a, 'm, 'n, 'b) t = ('a, 'm, 'n, 'b) gen
  type all_wrapped = Wrap : ('src, 'm, 'n, 'tgt) gen -> all_wrapped

  (* All the generators, by index.  This, and the chosen theory below, are restored if installing a mode theory fails.  The default names of the generators are in Gennames.Defaults. *)
  let all : all_wrapped Dynarray.t = Rollback.dynarray (Dynarray.create ())

  let name : type a m n b. (a, m, n, b) t -> string =
   fun (PK (_, i, _)) -> (Gennames.current ()).cells.(i)

  (* The generators with a given name, among the names in force, in order of generation.  There may be several, but no two of them share a horizontal source and have vertical targets one of which is a suffix of the other (see [conflicting_names]). *)
  let of_name (name : string) : all_wrapped list =
    List.map (Dynarray.get all)
      (Option.value ~default:[] (StringMap.find_opt name (Gennames.current ()).cell_index))

  (* All the generators, in order of generation. *)
  let to_list () : all_wrapped list = Dynarray.to_list all

  let compare : type dom1 mu1 nu1 cod1 dom2 mu2 nu2 cod2.
      (dom1, mu1, nu1, cod1) t ->
      (dom2, mu2, nu2, cod2) t ->
      (dom1 * mu1 * nu1 * cod1, dom2 * mu2 * nu2 * cod2) Eq.compare =
   fun (PK (m, x, n)) (PK (r, y, s)) ->
    match (Modality.compare m r, Modality.compare n s, x = y) with
    | Eq, Eq, true -> Eq
    | _ -> Neq
end

(* Generate a new generating 2-cell, with a default name. *)
let generate : type a m n b.
    string -> (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) gen =
 fun name m n ->
  let cell = PK (m, Dynarray.length Gen.all, n) in
  Dynarray.add_last Gennames.Defaults.cells name;
  Dynarray.add_last Gen.all (Wrap cell : Gen.all_wrapped);
  cell

type (_, _, _, _) t =
  | Gen : ('a, 'm, 'n, 'b) gen -> ('a, 'm, 'n, 'b) t
  | Id : ('a, 'm, 'b) Modality.t -> ('a, 'm, 'm, 'b) t
  | Hcomp :
      ('a, 'm, 'b, 'r, 'c, 'mr) Modality.comp
      * ('a, 'n, 'b, 's, 'c, 'ns) Modality.comp
      * ('b, 'r, 's, 'c) t
      * ('a, 'm, 'n, 'b) t
      -> ('a, 'mr, 'ns, 'c) t
  | Vcomp : ('a, 'n, 'r, 'b) t * ('a, 'm, 'n, 'b) t -> ('a, 'm, 'r, 'b) t

let of_gen : type a m n b. (a, m, n, b) gen -> (a, m, n, b) t = fun x -> Gen x

(* The index of a generating 2-cell, for specifying it as renameable in Gennames.slots. *)
let slot : type a m n b. (a, m, n, b) gen -> int = fun (PK (_, i, _)) -> i

type (_, _, _, _) adjunction =
  | Adjunction : {
      left : ('a, 'f, 'b) Modality.t;
      right : ('b, 'g, 'a) Modality.t;
      right_left : ('a, 'f, 'b, 'g, 'a, 'gf) Modality.comp;
      unit : ('a, 'a Modality.id, 'gf, 'a) t;
      left_right : ('b, 'g, 'a, 'f, 'b, 'fg) Modality.comp;
      counit : ('b, 'fg, 'b Modality.id, 'b) t;
    }
      -> ('a, 'f, 'g, 'b) adjunction

type (_, _, _) sinister = Sinister : ('a, 'f, 'g, 'b) adjunction -> ('a, 'f, 'b) sinister

(* An adjunction with a specified source mode but everything else existential. *)
type _ any_adjunction = Any_adjunction : ('a, 'f, 'g, 'b) adjunction -> 'a any_adjunction

let id_adjunction : type a. a Mode.t -> (a, a Modality.id, a Modality.id, a) adjunction =
 fun a ->
  let id = Modality.id a in
  Adjunction
    {
      left = id;
      right = id;
      right_left = Modality.comp_id id;
      left_right = Modality.comp_id id;
      unit = Id id;
      counit = Id id;
    }

let id_sinister : type a. a Mode.t -> (a, a Modality.id, a) sinister =
 fun a -> Sinister (id_adjunction a)

(* The composite of two adjunctions l₁ ⊣ r₁ and l₂ ⊣ r₂ is l₂l₁ ⊣ r₁r₂, with unit 1 ⇒ r₁l₁ ⇒ r₁r₂l₂l₁ and counit l₂l₁r₁r₂ ⇒ l₂r₂ ⇒ 1. *)
let comp_adjunction : type a l1 r1 b l2 r2 c l.
    (a, l1, b, l2, c, l) Modality.comp ->
    (b, l2, r2, c) adjunction ->
    (a, l1, r1, b) adjunction ->
    (a, l, c) sinister =
 fun l2l1 (Adjunction a2) (Adjunction a1) ->
  let (Comp r1r2) = Modality.comp a2.right in
  (* Unit *)
  let (Comp r1_r2l2) = Modality.comp (Modality.comp_out a2.right a2.right_left) in
  let (Comp r1r2l2_l1) = Modality.comp a1.left in
  let unit =
    Vcomp
      ( Hcomp (a1.right_left, r1r2l2_l1, Hcomp (Zero, r1_r2l2, Id a1.right, a2.unit), Id a1.left),
        a1.unit ) in
  let right_left =
    Modality.comp_assocr (Modality.comp_assocl r1r2 a2.right_left r1_r2l2) l2l1 r1r2l2_l1 in
  (* Counit *)
  let (Comp l2_l1r1) = Modality.comp (Modality.comp_out a1.left a1.left_right) in
  let (Comp l2l1r1_r2) = Modality.comp a2.right in
  let counit =
    Vcomp
      ( a2.counit,
        Hcomp (l2l1r1_r2, a2.left_right, Hcomp (l2_l1r1, Zero, Id a2.left, a1.counit), Id a2.right)
      ) in
  let left_right =
    Modality.comp_assocr (Modality.comp_assocl l2l1 a1.left_right l2_l1r1) r1r2 l2l1r1_r2 in
  Sinister
    (Adjunction
       {
         left = Modality.comp_out a2.left l2l1;
         right = Modality.comp_out a1.right r1r2;
         right_left;
         unit;
         left_right;
         counit;
       })

(* Accessors for the data of an adjunction. *)
let adj_left : type a f g b. (a, f, g, b) adjunction -> (a, f, b) Modality.t = function
  | Adjunction { left; _ } -> left

let adj_right : type a f g b. (a, f, g, b) adjunction -> (b, g, a) Modality.t = function
  | Adjunction { right; _ } -> right

(* Decide whether an adjunction is the identity adjunction, giving type-level equations if so.  This is used to take fast paths (and preserve pre-modal behavior exactly) for ordinary non-modal fields, which are stored as fields modal over the identity adjunction. *)
let compare_adjunction_id : type a f g b.
    (a, f, g, b) adjunction -> (f * g * b, a Modality.id * a Modality.id * a) Eq.compare = function
  | Adjunction { left; right; _ } -> (
      match Modality.compare_id left with
      | Neq -> Neq
      | Eq -> (
          match Modality.compare_id right with
          | Neq -> Neq
          | Eq -> Eq))

(* Decide whether two adjunctions with the same source mode are the same, giving type-level equations if so.  An adjunction is determined by its two modalities, so it suffices to compare those.  This is used to match up the adjunction stored in a codatatype's field declaration with the one stored in a comatch's field, whose existential types are a priori unrelated. *)
let compare_adjunction : type a f g b f2 g2 b2.
    (a, f, g, b) adjunction -> (a, f2, g2, b2) adjunction -> (f * g * b, f2 * g2 * b2) Eq.compare =
 fun (Adjunction { left; right; _ }) (Adjunction { left = left2; right = right2; _ }) ->
  match Modality.compare left left2 with
  | Neq -> Neq
  | Eq -> (
      match Modality.compare right right2 with
      | Neq -> Neq
      | Eq -> Eq)

type _ parametric_locker =
  | Locker : ('a, 'm, 'a) Modality.t * ('a, 'm, 'a Modality.id, 'a) t -> 'a parametric_locker

module type Theory = sig
  val sinister : ('a, 'm, 'b) Modality.t -> ('a, 'm, 'b) sinister option
  val compare : ('a, 'm, 'n, 'b) t -> ('a, 'm, 'n, 'b) t -> bool

  (* The cell between two modalities, if there is exactly one.  None means that there are none, or more than one, or that the theory can't tell. *)
  val find_unique : ('a, 'm, 'b) Modality.t -> ('a, 'n, 'b) Modality.t -> ('a, 'm, 'n, 'b) t option

  (* All the cells between two modalities: Some of a list asserts that it contains all of them (so in particular there are finitely many), while None makes no assertion (there might be infinitely many, or the theory might not know how to find them).  This is separate from find_unique, since a theory may be able to tell quickly that there isn't a unique cell when enumerating them all would take longer, and most callers only need to know whether there is a unique one. *)
  val find_all :
    ('a, 'm, 'b) Modality.t -> ('a, 'n, 'b) Modality.t -> ('a, 'm, 'n, 'b) t list option

  val parametric_locker : 'a Mode.t -> ('a parametric_locker, string) Result.t
  val to_string : ('a, 'm, 'n, 'b) t -> string
end

let theory : (module Theory) ref =
  Rollback.ref
    (module struct
      let sinister _ = failwith "Modalcell.theory not set"
      let compare _ _ = failwith "Modalcell.theory not set"
      let find_unique _ _ = failwith "Modalcell.theory not set"
      let find_all _ _ = failwith "Modalcell.theory not set"
      let parametric_locker _ = Error "undefined mode theory"
      let to_string _ = failwith "Modalcell.theory not set"
    end : Theory)

let choose_theory (t : (module Theory)) = theory := t

(* Ask the current theory whether a modality is sinister (a declared left adjoint), obtaining the adjunction data if so. *)
let sinister : type a f b. (a, f, b) Modality.t -> (a, f, b) sinister option =
 fun f ->
  let module T = (val !theory) in
  T.sinister f

type (_, _) wrapped = Wrap : ('a, 'm, 'n, 'b) t -> ('a, 'b) wrapped
type (_, _, _) cod_wrapped = Wrap : ('a, 'm, 'n, 'b) t -> ('a, 'm, 'b) cod_wrapped
type (_, _, _) dom_wrapped = Wrap : ('a, 'm, 'n, 'b) t -> ('a, 'n, 'b) dom_wrapped
type _ cod2_wrapped = Wrap : ('a, 'm, 'n, 'b) t -> 'a cod2_wrapped
type _ dom2_wrapped = Wrap : ('a, 'm, 'n, 'b) t -> 'b dom2_wrapped

let rec hsrc : type a m n b. (a, m, n, b) t -> a Mode.t = function
  | Gen (PK (m, _, _)) -> Modality.src m
  | Id m -> Modality.src m
  | Hcomp (_, _, _, x) -> hsrc x
  | Vcomp (_, x) -> hsrc x

let rec htgt : type a m n b. (a, m, n, b) t -> b Mode.t = function
  | Gen (PK (m, _, _)) -> Modality.tgt m
  | Id m -> Modality.tgt m
  | Hcomp (_, _, y, _) -> htgt y
  | Vcomp (_, x) -> htgt x

let rec vsrc : type a m n b. (a, m, n, b) t -> (a, m, b) Modality.t = function
  | Gen (PK (m, _, _)) -> m
  | Id m -> m
  | Hcomp (mr, _, y, _) -> Modality.comp_out (vsrc y) mr
  | Vcomp (_, x) -> vsrc x

let rec vtgt : type a m n b. (a, m, n, b) t -> (a, n, b) Modality.t = function
  | Gen (PK (_, _, n)) -> n
  | Id m -> m
  | Hcomp (_, ns, y, _) -> Modality.comp_out (vtgt y) ns
  | Vcomp (y, _) -> vtgt y

let compare : type dom1 mu1 nu1 cod1 dom2 mu2 nu2 cod2.
    (dom1, mu1, nu1, cod1) t ->
    (dom2, mu2, nu2, cod2) t ->
    (dom1 * mu1 * nu1 * cod1, dom2 * mu2 * nu2 * cod2) Eq.compare =
 fun x y ->
  let module T = (val !theory) in
  match (Modality.compare (vsrc x) (vsrc y), Modality.compare (vtgt x) (vtgt y)) with
  | Eq, Eq -> if T.compare x y then Eq else Neq
  | _ -> Neq

let id : type dom modality cod. (dom, modality, cod) Modality.t -> (dom, modality, modality, cod) t
    =
 fun m -> Id m

let id2 : type mode. mode Mode.t -> (mode, mode Modality.id, mode Modality.id, mode) t =
 fun x -> id (Modality.id x)

(* Whether a cell is the identity on an identity modality.  This is stronger than is_id, which allows the identity on any modality. *)
let compare_id2 : type dom mu nu cod.
    (dom, mu, nu, cod) t -> (dom * mu * nu, cod * dom Modality.id * dom Modality.id) Eq.compare =
 fun x ->
  match x with
  | Id m -> (
      match Modality.compare_id m with
      | Eq -> Eq
      | Neq -> Neq)
  | _ -> (
      match compare x (id2 (hsrc x)) with
      | Eq -> Eq
      | Neq -> Neq)

(* Whether a cell is an identity on some (not necessarily identity) modality. *)
let is_id : type dom mu nu cod. (dom, mu, nu, cod) t -> bool = function
  | Id _ -> true
  | x -> (
      match compare x (id (vsrc x)) with
      | Eq -> true
      | Neq -> false)

let hcomp : type a m n b r s c mr ns.
    (a, m, b, r, c, mr) Modality.comp ->
    (a, n, b, s, c, ns) Modality.comp ->
    (b, r, s, c) t ->
    (a, m, n, b) t ->
    (a, mr, ns, c) t =
 fun mr ns x y -> Hcomp (mr, ns, x, y)

let hcomp_wrapped : type a m n b r s c. (b, m, n, c) t -> (a, r, s, b) t -> (a, c) wrapped =
 fun x y ->
  let (Comp mr) = Modality.comp (vsrc y) in
  let (Comp ns) = Modality.comp (vtgt y) in
  Wrap (hcomp mr ns x y)

let postwhisker : type a r s b m c mr ms.
    (a, r, b, m, c, mr) Modality.comp ->
    (a, s, b, m, c, ms) Modality.comp ->
    (b, m, c) Modality.t ->
    (a, r, s, b) t ->
    (a, mr, ms, c) t =
 fun mr ms m x -> hcomp mr ms (id m) x

let postwhisker_wrapped : type a r s b m c. (b, m, c) Modality.t -> (a, r, s, b) t -> (a, c) wrapped
    =
 fun m x -> hcomp_wrapped (id m) x

let prewhisker : type a r b m n c mr nr.
    (a, r, b, m, c, mr) Modality.comp ->
    (a, r, b, n, c, nr) Modality.comp ->
    (b, m, n, c) t ->
    (a, r, b) Modality.t ->
    (a, mr, nr, c) t =
 fun mr nr x m -> hcomp mr nr x (id m)

let prewhisker_wrapped : type a r b m n c. (b, m, n, c) t -> (a, r, b) Modality.t -> (a, c) wrapped
    =
 fun x m -> hcomp_wrapped x (id m)

let rec bprewhisker : type a r b m n c mr nr.
    (a, r, b, m, c, mr) Modality.bcomp ->
    (a, r, b, n, c, nr) Modality.bcomp ->
    (b, m, n, c) t ->
    (a, mr, nr, c) t =
 fun mr nr x ->
  match (mr, nr) with
  | Zero, Zero -> x
  | Suc (g1, mr), Suc (g2, nr) ->
      let Eq = Modality.Gen.src_uniq g1 g2 in
      bprewhisker mr nr
        (prewhisker
           (Suc (Zero, g1))
           (Suc (Zero, g2))
           x
           (Path (Suc (Zero, g2), Modality.Gen.tgt g2)))

let vcomp : type a m n r b. (a, n, r, b) t -> (a, m, n, b) t -> (a, m, r, b) t =
 fun x y -> Vcomp (x, y)

let vcomp_extending : type a m k kn b n s c.
    (c, k, b) Modality.t ->
    (a, n, c, k, b, kn) Modality.comp ->
    (a, n, s, c) t ->
    (a, m, kn, b) t ->
    (a, m, b) cod_wrapped =
 fun k compn x y ->
  let (Comp comps) = Modality.comp (vtgt x) in
  let kx = postwhisker compn comps k x in
  Wrap (vcomp kx y)

type (_, _, _, _, _, _) find_unique =
  | Unique : ('a, 'm, 'n, 'b) t -> ('a, 'm, 'b, 'a, 'n, 'b) find_unique

let find_unique : type a m n b c d.
    (a, m, b) Modality.t -> (c, n, d) Modality.t -> (a, m, b, c, n, d) find_unique option =
 fun m n ->
  let module T = (val !theory) in
  match
    (Mode.compare (Modality.src m) (Modality.src n), Mode.compare (Modality.tgt m) (Modality.tgt n))
  with
  | Eq, Eq -> (
      match T.find_unique m n with
      | Some a -> Some (Unique a)
      | None -> None)
  | _ -> None

(* All the cells between two modalities, if the mode theory can enumerate them (see Theory).  If the modalities don't have the same source and target modes, there are none. *)
type (_, _, _, _, _, _) find_all =
  | All : ('a, 'm, 'n, 'b) t list -> ('a, 'm, 'b, 'a, 'n, 'b) find_all
  | Incompatible : ('a, 'm, 'b, 'c, 'n, 'd) find_all

let find_all : type a m n b c d.
    (a, m, b) Modality.t -> (c, n, d) Modality.t -> (a, m, b, c, n, d) find_all option =
 fun m n ->
  let module T = (val !theory) in
  match
    (Mode.compare (Modality.src m) (Modality.src n), Mode.compare (Modality.tgt m) (Modality.tgt n))
  with
  | Eq, Eq -> Option.map (fun cells -> All cells) (T.find_all m n)
  | _ -> Some Incompatible

let parametric_locker m =
  let module T = (val !theory) in
  if Endpoints.internal () then Locker (Modality.id m, id2 m)
  else
    match T.parametric_locker m with
    | Ok l -> l
    | Error str -> failwith ("mode theory " ^ str ^ " doesn't support external parametricity")

(* The name of a key is a horizontal composite of generating cells and modalities, in applicative order, which we resolve starting from its horizontal source [mode]: each component must start where the ones to its right end.  A modality name is thus resolved knowing its source.  But a cell name may still have several meanings there, so we also use the locks at the end of the context, which the vertical target of the key must match.  The vertical target of the components to the right of any point is a suffix of that of the whole key (in applicative order), so it must already match those locks; [matches] tests this, returning some evidence of the match.  Since cells with the same name have vertical targets no one of which is a suffix of another (see [conflicting_names]), and hence so do the composites obtained by extending a meaning of the components to their right by each of them, this leaves at most one meaning at each step.

   Unfortunately, it's not easy for the parser/lexer to store the locations of the individual pieces, so we give them all the location of the entire key. *)
let of_name : type mode r.
    mode Mode.t ->
    (mode cod2_wrapped -> r option) ->
    string list located ->
    ( r,
      [ `Not_found of string located
      | `Wrong_src of Mode.wrapped list * string located * Mode.wrapped
      | `Key_mismatch of string list located * mode cod2_wrapped list ] )
    Result.t =
 fun mode matches names ->
  (* The first of some candidate meanings of the components so far that matches the locks, or else the error reporting that none do. *)
  let rec choose names all = function
    | [] -> Error (`Key_mismatch (names, all))
    | cell :: cells -> (
        match matches cell with
        | Some r -> Ok (cell, r)
        | None -> choose names all cells) in
  let rec go names =
    match names.value with
    | [] ->
        let id = (Wrap (id2 mode) : mode cod2_wrapped) in
        choose names [ id ] [ id ]
    | name :: rest -> (
        match go (locate_opt names.loc rest) with
        | Error e -> Error e
        | Ok (Wrap rest, _) -> (
            let lname = locate_opt names.loc name in
            match Gen.of_name name with
            | [] -> (
                match Modality.of_name_src [ lname ] (htgt rest) with
                | Ok (Wrap m) ->
                    let (Wrap output) = hcomp_wrapped (id m) rest in
                    let output = (Wrap output : mode cod2_wrapped) in
                    choose names [ output ] [ output ]
                | Error ((`Not_found _ | `Wrong_src _) as e) -> Error e)
            | gs -> (
                match
                  List.filter_map
                    (fun (Gen.Wrap g) ->
                      let cell = of_gen g in
                      match Mode.compare (hsrc cell) (htgt rest) with
                      | Eq ->
                          let (Wrap output) = hcomp_wrapped cell rest in
                          Some (Wrap output : mode cod2_wrapped)
                      | Neq -> None)
                    gs
                with
                | [] ->
                    Error
                      (`Wrong_src
                         ( List.map (fun (Gen.Wrap g) -> Mode.Wrap (hsrc (of_gen g))) gs,
                           lname,
                           Mode.Wrap (htgt rest) ))
                | cells -> choose names cells cells))) in
  Result.map snd (go names)

(* Whether one of two modalities with the same source is a suffix of the other, in their applicative order, i.e. a segment of it on the source side.  This is how the vertical target of a key is matched against the locks at the end of a context (see [Tctx.find_plus_with_locks]). *)
let suffix_comparable : type a m b n c. (a, m, b) Modality.t -> (a, n, c) Modality.t -> bool =
 fun m n -> Option.is_some (Modality.factor m n) || Option.is_some (Modality.factor n m)

(* The names that some names give to two generating cells whose vertical targets have the same source (the horizontal source of the cells) and one of which is a suffix of the other.  A key is resolved knowing its horizontal source and the locks at the end of the context, which its vertical target must match, and two such cells are exactly those that could both match. *)
let conflicting_names (names : Gennames.t) : string list =
  let conflict i j =
    let (Gen.Wrap g) = Dynarray.get Gen.all i in
    let (Gen.Wrap h) = Dynarray.get Gen.all j in
    let g = of_gen g and h = of_gen h in
    match Mode.compare (hsrc g) (hsrc h) with
    | Eq -> suffix_comparable (vtgt g) (vtgt h)
    | Neq -> false in
  let rec conflicts = function
    | [] -> false
    | i :: is -> List.exists (conflict i) is || conflicts is in
  List.filter_map
    (fun (name, is) -> if conflicts is then Some name else None)
    (StringMap.bindings names.cell_index)

(* How the mode theories' [to_string] functions display identity cells.  As for modalities, we don't allow it as the name of any generating cell (see [Rename.check_names]). *)
let identity_name = "id"

let to_string : type a m n b. (a, m, n, b) t -> string =
 fun m ->
  let module T = (val !theory) in
  T.to_string m

(* A "normal form" for a 2-cell, to be printed as a sequence of key applications: a vertical composite (outer list) of horizontal composites / whiskerings (inner list) of key and modality names. *)
type (_, _, _, _) necklace =
  | Necklace_id : 'x Mode.t -> ('x, 'x Modality.id, 'x Modality.id, 'x) necklace
  | Necklace_whisker :
      ('b, 'r, 's, 'c) necklace * ('a, 'm, 'b) Modality.Gen.t
      -> ('a, ('r, 'm) Modality.suc, ('s, 'm) Modality.suc, 'c) necklace
  | Necklace_hcomp :
      ('a, 'm, 'b, 'r, 'c, 'mr) Modality.comp
      * ('a, 'n, 'b, 's, 'c, 'ns) Modality.comp
      * ('b, 'r, 's, 'c) necklace
      * ('a, 'm, 'n, 'b) Gen.t
      -> ('a, 'mr, 'ns, 'c) necklace

let rec necklace_src : type a m n b. (a, m, n, b) necklace -> (a, m, b) Modality.t = function
  | Necklace_id x -> Modality.id x
  | Necklace_whisker (n, g) -> Modality.suc (necklace_src n) g
  | Necklace_hcomp (doms, _, n, _) -> Modality.comp_out (necklace_src n) doms

let rec necklace_tgt : type a m n b. (a, m, n, b) necklace -> (a, n, b) Modality.t = function
  | Necklace_id x -> Modality.id x
  | Necklace_whisker (n, g) -> Modality.suc (necklace_tgt n) g
  | Necklace_hcomp (_, cods, n, _) -> Modality.comp_out (necklace_tgt n) cods

let rec necklace_whisker : type a m b. (a, m, b) Modality.t -> (a, m, m, b) necklace =
 fun m ->
  match m with
  | Path (Zero, x) -> Necklace_id x
  | Path (Suc (m, g), x) -> Necklace_whisker (necklace_whisker (Path (m, x)), g)

let rec necklace_hcomp : type a m n b r s c mr ns.
    (a, m, b, r, c, mr) Modality.comp ->
    (a, n, b, s, c, ns) Modality.comp ->
    (b, r, s, c) necklace ->
    (a, m, n, b) necklace ->
    (a, mr, ns, c) necklace =
 fun doms cods a b ->
  match b with
  | Necklace_id _ ->
      let Zero, Zero = (doms, cods) in
      a
  | Necklace_whisker (b, g) ->
      let Suc (doms, g1), Suc (cods, g2) = (doms, cods) in
      let Eq = Modality.Gen.tgt_uniq g1 g2 in
      let Eq = Modality.Gen.tgt_uniq g g2 in
      Necklace_whisker (necklace_hcomp doms cods a b, g)
  | Necklace_hcomp (bg_doms, bg_cods, b, c) ->
      let (Comp ab_doms) = Modality.comp (necklace_src b) in
      let (Comp ab_cods) = Modality.comp (necklace_tgt b) in
      let ab_g_doms = Modality.comp_assocl ab_doms bg_doms doms in
      let ab_g_cods = Modality.comp_assocl ab_cods bg_cods cods in
      Necklace_hcomp (ab_g_doms, ab_g_cods, necklace_hcomp ab_doms ab_cods a b, c)

let necklace_postwhisker : type a r s b m c mr ms.
    (a, r, b, m, c, mr) Modality.comp ->
    (a, s, b, m, c, ms) Modality.comp ->
    (b, m, c) Modality.t ->
    (a, r, s, b) necklace ->
    (a, mr, ms, c) necklace =
 fun doms cods m n -> necklace_hcomp doms cods (necklace_whisker m) n

let necklace_prewhisker : type a r b m n c mr nr.
    (a, r, b, m, c, mr) Modality.comp ->
    (a, r, b, n, c, nr) Modality.comp ->
    (b, m, n, c) necklace ->
    (a, r, b) Modality.t ->
    (a, mr, nr, c) necklace =
 fun doms cods n m -> necklace_hcomp doms cods n (necklace_whisker m)

let rec necklace_trivial : type a m n b. (a, m, n, b) necklace -> (m, n) Eq.t option = function
  | Necklace_id _ -> Some Eq
  | Necklace_whisker (n, _) -> (
      match necklace_trivial n with
      | Some Eq -> Some Eq
      | None -> None)
  | Necklace_hcomp (_, _, _, _) -> None

(* As we inspect the necklace from right to left (source to target), we accumulate names but also a not-yet-named modality, so that we can pass a maximal modality to Modality.name at once (and get it concatenated to a single string in the one-character case). *)
let rec necklace_name : type x m y n r z.
    (y, n, r, z) necklace -> (x, m, y) Modality.fwd -> string list -> string list =
 fun n m names ->
  match n with
  | Necklace_id _y ->
      (* let (Wrap m) = Modality.of_fwd y m in
         Modality.name m @ names *)
      (* We omit any postwhiskering, since it isn't necessary for re-parsing. *)
      names
  | Necklace_whisker (n, g) -> necklace_name n (Cons (g, m)) names
  | Necklace_hcomp (_, _, n, g) ->
      let (Wrap m) = Modality.of_fwd (hsrc (of_gen g)) m in
      necklace_name n Nil ((Gen.name g :: Modality.name m) @ names)

type (_, _, _, _) nf =
  | Nf_id : ('x, 'm, 'y) Modality.t -> ('x, 'm, 'm, 'y) nf
  | Nf_vcomp : ('a, 'n, 'r, 'b) nf * ('a, 'm, 'n, 'b) necklace -> ('a, 'm, 'r, 'b) nf

let rec nf_vcomp : type a m n r b. (a, n, r, b) nf -> (a, m, n, b) nf -> (a, m, r, b) nf =
 fun a b ->
  match b with
  | Nf_id _ -> a
  | Nf_vcomp (b, n) -> Nf_vcomp (nf_vcomp a b, n)

let rec nf_postwhisker : type a r s b m c mr ms.
    (a, r, b, m, c, mr) Modality.comp ->
    (a, s, b, m, c, ms) Modality.comp ->
    (b, m, c) Modality.t ->
    (a, r, s, b) nf ->
    (a, mr, ms, c) nf =
 fun mr ms m x ->
  match x with
  | Nf_id _ ->
      let Eq = Modality.comp_uniq mr ms in
      Nf_id (Modality.comp_out m mr)
  | Nf_vcomp (x, w) ->
      let (Comp mids) = Modality.comp (necklace_tgt w) in
      Nf_vcomp (nf_postwhisker mids ms m x, necklace_postwhisker mr mids m w)

let rec nf_prewhisker : type a r b m n c mr nr.
    (a, r, b, m, c, mr) Modality.comp ->
    (a, r, b, n, c, nr) Modality.comp ->
    (b, m, n, c) nf ->
    (a, r, b) Modality.t ->
    (a, mr, nr, c) nf =
 fun doms cods a m ->
  match a with
  | Nf_id r ->
      let Eq = Modality.comp_uniq doms cods in
      Nf_id (Modality.comp_out r doms)
  | Nf_vcomp (a, w) ->
      let (Comp mids) = Modality.comp m in
      Nf_vcomp (nf_prewhisker mids cods a m, necklace_prewhisker doms mids w m)

let rec nf_hcomp : type a m n b r s c mr ns.
    (a, m, b, r, c, mr) Modality.comp ->
    (a, n, b, s, c, ns) Modality.comp ->
    (b, r, s, c) nf ->
    (a, m, n, b) nf ->
    (a, mr, ns, c) nf =
 fun doms cods a b ->
  match (a, b) with
  | Nf_id r, Nf_id _ ->
      let Eq = Modality.comp_uniq doms cods in
      Nf_id (Modality.comp_out r doms)
  | Nf_vcomp _, Nf_id m -> nf_prewhisker doms cods a m
  | Nf_id n, Nf_vcomp _ -> nf_postwhisker doms cods n b
  | Nf_vcomp (a, x), Nf_vcomp (b, y) ->
      let (Comp mids) = Modality.comp (necklace_tgt y) in
      Nf_vcomp (nf_hcomp mids cods a b, necklace_hcomp doms mids x y)

(* We call this a "pre-nf" because it hasn't yet had the trivial necklaces removed. *)
let rec pre_nf : type x m n y. (x, m, n, y) t -> (x, m, n, y) nf = function
  | Id m -> Nf_id m
  | Gen g ->
      let m, n = (vsrc (of_gen g), vtgt (of_gen g)) in
      let y = Modality.tgt m in
      Nf_vcomp (Nf_id n, Necklace_hcomp (Modality.id_comp m, Modality.id_comp n, Necklace_id y, g))
  | Hcomp (doms, cods, a, b) ->
      let a, b = (pre_nf a, pre_nf b) in
      nf_hcomp doms cods a b
  | Vcomp (a, b) -> nf_vcomp (pre_nf a) (pre_nf b)

(* This function removes the trivial necklaces. *)
let rec normalize : type x m n y. (x, m, n, y) nf -> (x, m, n, y) nf =
 fun x ->
  match x with
  | Nf_id _ -> x
  | Nf_vcomp (x, w) -> (
      match necklace_trivial w with
      | Some Eq -> normalize x
      | None -> Nf_vcomp (normalize x, w))

(* The names of the necklaces of a normal form, innermost (first applied) first.  In Nf_vcomp (x, n) the necklace n is applied before x. *)
let rec nf_name : type x m n y. (x, m, n, y) nf -> string list list = function
  | Nf_id _ -> []
  | Nf_vcomp (x, n) -> necklace_name n Nil [] :: nf_name x

let name : type a m n b. (a, m, n, b) t -> string list list =
 fun x -> nf_name (normalize (pre_nf x))
