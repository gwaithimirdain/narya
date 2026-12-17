open Util
open Signatures
open Singleton

(* ********** Strict faces ********** *)

(* A strict face is an order-preserving partial map that is surjective and with an endpoint index assigned to each element not mapping to the codomain.  A generalized strict face allows alternative notions of "endpoint". *)

module GSFace (E : Fam2) = struct
  type (_, _) sface =
    | Zero : (D.zero, D.zero) sface
    | End : ('m, 'n) sface * 'g D.G.t * ('g, 'l) E.t -> ('m, ('n, 'g) D.suc) sface
    | Mid : ('m, 'n) sface * 'g D.G.t -> (('m, 'g) D.suc, ('n, 'g) D.suc) sface

  let rec id_sface : type n. n D.t -> (n, n) sface = function
    | Word Zero -> Zero
    | Word (Suc (n, g)) -> Mid (id_sface (Word n), g)

  let rec dom_sface : type m n. (m, n) sface -> m D.t = function
    | Zero -> Word Zero
    | End (f, _, _) ->
        let (Word s) = dom_sface f in
        Word s
    | Mid (f, g) ->
        let (Word s) = dom_sface f in
        Word (Suc (s, g))

  let rec comp_sface : type m n k. (n, k) sface -> (m, n) sface -> (m, k) sface =
   fun a b ->
    match (a, b) with
    | Zero, Zero -> Zero
    | End (a', g, e), _ -> End (comp_sface a' b, g, e)
    | Mid (a', _), End (b', g, e) -> End (comp_sface a' b', g, e)
    | Mid (a', g), Mid (b', _) -> Mid (comp_sface a' b', g)

  (* A "residual" of a strict face and an index picks out the image of that index and the strict face with that index and its image (if any) removed.  This is used to compose non-strict faces and operators.  The residual is indexed by the generator of the extracted element, so that callers can see at the type level that it matches the generator they removed from the codomain. *)

  type (_, _, _) sface_residual =
    | Residual_End : ('m, 'n) sface * ('g, 'l) E.t -> ('m, 'g, 'n) sface_residual
    | Residual_Mid : ('m, 'n) sface * ('m, 'g, 'msuc) D.insert -> ('msuc, 'g, 'n) sface_residual

  let rec sface_residual : type m n g npred.
      (m, n) sface -> (npred, g, n) D.insert -> (m, g, npred) sface_residual =
   fun f k ->
    match (k, f) with
    | Now, End (f', _, e) -> Residual_End (f', e)
    | Now, Mid (f', _) -> Residual_Mid (f', Now)
    | Later k', End (f', g, e) -> (
        match sface_residual f' k' with
        | Residual_End (f'', e') -> Residual_End (End (f'', g, e), e')
        | Residual_Mid (f'', l) -> Residual_Mid (End (f'', g, e), l))
    | Later k', Mid (f', g) -> (
        match sface_residual f' k' with
        | Residual_End (f'', e') -> Residual_End (Mid (f'', g), e')
        | Residual_Mid (f'', l) -> Residual_Mid (Mid (f'', g), Later l))

  let rec is_id_sface : type m n. (m, n) sface -> (m, n) Eq.t option = function
    | Zero -> Some Eq
    | End _ -> None
    | Mid (f, _) -> (
        match is_id_sface f with
        | Some Eq -> Some Eq
        | None -> None)

  (* Concatenate two strict faces left-to-right. *)
  let rec sface_plus_sface : type m n mn k p kp.
      (k, m) sface -> (m, n, mn) D.plus -> (k, p, kp) D.plus -> (p, n) sface -> (kp, mn) sface =
   fun fkm mn kp fpn ->
    match (fpn, mn, kp) with
    | Zero, Zero, Zero -> fkm
    | End (fpn, g, e), Suc (mn, _), kp -> End (sface_plus_sface fkm mn kp fpn, g, e)
    | Mid (fpn, g), Suc (mn, _), Suc (kp, _) -> Mid (sface_plus_sface fkm mn kp fpn, g)

  (* In particular, we can extend by identities on the right or left. *)

  let sface_plus : type m n mn k kn.
      (k, m) sface -> (m, n, mn) D.plus -> (k, n, kn) D.plus -> (kn, mn) sface =
   fun f mn kn -> sface_plus_sface f mn kn (id_sface (D.plus_right mn))

  let plus_sface : type m n nm k nk.
      n D.t -> (n, m, nm) D.plus -> (n, k, nk) D.plus -> (k, m) sface -> (nk, nm) sface =
   fun n nm nk f -> sface_plus_sface (id_sface n) nm nk f
end

include GSFace (Endpoints)

(* An optional sface allows "missing" endpoints. *)
module OptEndpoints = struct
  type ('g, 'l) t = ('g, 'l) Endpoints.t option
end

module Opt = GSFace (OptEndpoints)

type ('a, 'b) opt_sface = ('a, 'b) Opt.sface

let rec sface_of_opt : type a b. (a, b) opt_sface -> (a, b) sface option =
 fun f ->
  let open Monad.Ops (Monad.Maybe) in
  match f with
  | Zero -> return Zero
  | End (f, g, e) ->
      let* e = e in
      let* f = sface_of_opt f in
      return (End (f, g, e))
  | Mid (f, g) ->
      let* f = sface_of_opt f in
      return (Mid (f, g))

let rec opt_of_sface : type a b. (a, b) sface -> (a, b) opt_sface =
 fun f ->
  match f with
  | Zero -> Zero
  | End (f, g, e) -> End (opt_of_sface f, g, Some e)
  | Mid (f, g) -> Mid (opt_of_sface f, g)

let comp_opt_sface : type m n k. (n, k) opt_sface -> (m, n) opt_sface -> (m, k) opt_sface =
 fun x y -> Opt.comp_sface x y

let rec cod_sface : type m n. (m, n) sface -> n D.t = function
  | Zero -> Word Zero
  | End (f, g, _) ->
      let (Word s) = cod_sface f in
      Word (Suc (s, g))
  | Mid (f, g) ->
      let (Word s) = cod_sface f in
      Word (Suc (s, g))

(* Zero has only the trivial strict face *)
let sface_zero : type n. (n, D.zero) sface -> (n, D.zero) Eq.t = function
  | Zero -> Eq

type _ sface_of = SFace_of : ('m, 'n) sface -> 'n sface_of

(* Insert an element in the codomain and domain of a strict face, with the same numerical De Bruijn index. *)

type (_, _, _) insert_sface =
  | Insert_sface : ('m, 'g, 'msuc) D.insert * ('msuc, 'nsuc) sface -> ('m, 'g, 'nsuc) insert_sface

let rec insert_sface : type m n g nsuc.
    (m, n) sface -> g D.G.t -> (n, g, nsuc) D.insert -> (m, g, nsuc) insert_sface =
 fun f g i ->
  match i with
  | Now -> Insert_sface (Now, Mid (f, g))
  | Later i -> (
      match f with
      | End (f, h, e) ->
          let (Insert_sface (i, f)) = insert_sface f g i in
          Insert_sface (i, End (f, h, e))
      | Mid (f, h) ->
          let (Insert_sface (i, f)) = insert_sface f g i in
          Insert_sface (Later i, Mid (f, h)))

(* Conversely, any strict face of a sum decomposes as a sum. *)

type (_, _, _) sface_of_plus =
  | SFace_of_plus :
      ('m, 'l, 'ml) D.plus * ('m, 'n) sface * ('l, 'k) sface
      -> ('ml, 'n, 'k) sface_of_plus

let rec sface_of_plus : type ml n k nk.
    (n, k, nk) D.plus -> (ml, nk) sface -> (ml, n, k) sface_of_plus =
 fun nk f ->
  match nk with
  | Zero -> SFace_of_plus (D.Zero, f, Zero)
  | Suc (nk, _) -> (
      match f with
      | End (f, g, e) ->
          let (SFace_of_plus (ml, f1, f2)) = sface_of_plus nk f in
          SFace_of_plus (ml, f1, End (f2, g, e))
      | Mid (f, g) ->
          let (SFace_of_plus (ml, f1, f2)) = sface_of_plus nk f in
          SFace_of_plus (Suc (ml, g), f1, Mid (f2, g)))

(* As long as there is at least one endpoint, any dimension has at least one zero-dimensional face. *)

let rec vertex : type n. n D.t -> (D.zero, n) sface option = function
  | Word Zero -> Some Zero
  | Word (Suc (n, g)) -> (
      let (Len l) = Endpoints.arity g in
      match Endpoints.len l with
      | N.Nat (Suc _) -> (
          match vertex (Word n) with
          | Some s -> Some (End (s, g, (l, Top)))
          | None -> None)
      | N.Nat Zero -> None)

(* A strict face of a singleton dimension is either the identity or an endpoint. *)

let singleton_sface : type m n l.
    (m, n) sface -> (n, l) singleton_len -> [ `End of l N.index | `Mid of (m, n) Eq.t ] =
 fun s (Singleton_len l) ->
  match s with
  | End (Zero, _, (l', i)) ->
      let Eq = Endpoints.uniq l l' in
      `End i
  | Mid (Zero, _) -> `Mid Eq

(* Converting to and from strings *)

type any_sface = Any_sface : ('n, 'k) sface -> any_sface

let rec string_of_sface : type n k. ?unicode:bool -> (n, k) sface -> string =
 fun ?(unicode = false) fa ->
  match fa with
  | Zero -> ""
  | End (fa, _, e) -> Endpoints.to_string ~unicode e ^ string_of_sface ~unicode fa
  | Mid (fa, g) -> Endpoints.mid_to_string ~unicode g ^ string_of_sface ~unicode fa

(* A face of a cube is written as a string of digits, one for each direction of the dimension of the cube, starting with its last direction.  Each digit is interpreted according to the arity of its direction (see Endpoints), so the string can only be interpreted once that dimension is known. *)
let sface_of_string : type n. n D.t -> string -> n sface_of option =
 fun n str ->
  let len = String.length str in
  let rec go : type n. n D.t -> int -> n sface_of option =
   fun n i ->
    match n with
    | Word Zero -> if i = len then Some (SFace_of Zero) else None
    | Word (Suc (n', g)) -> (
        if i >= len then None
        else
          let (Len l) = Endpoints.arity g in
          match (Endpoints.of_char l str.[i], go (Word n') (i + 1)) with
          | Ok (Some e), Some (SFace_of fa) -> Some (SFace_of (End (fa, g, e)))
          | Ok None, Some (SFace_of fa) -> Some (SFace_of (Mid (fa, g)))
          | _ -> None) in
  go n 0

(* Whether a string could denote a face of a cube of some dimension: all its characters are digits that are at most the arity of some direction. *)
let is_face_string : string -> bool =
 fun str ->
  let max_arity =
    List.fold_left
      (fun m (Dir.Wrap g) ->
        let (Len l) = Endpoints.arity g in
        max m (N.to_int (Endpoints.len l)))
      (-1) (Dir.all ()) in
  String.length str > 0
  && String.for_all (fun c -> c >= '0' && c <= '9' && Char.code c - Char.code '0' <= max_arity) str
