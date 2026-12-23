open Util

(* A word is a singleton if it consists of exactly one generator, of any kind. *)
type _ is_singleton = One : 'g D.G.t -> (D.zero, 'g) D.suc is_singleton

(* Decomposing a word as a direct successor of another word, obtained by adding one generator. *)
type _ is_suc = Is_suc : 'n D.t * ('n, 'one, 'm) D.plus * 'one is_singleton -> 'm is_suc

(* Any positive word is a successor. *)
let suc_pos : type n. n D.pos -> n is_suc = fun (Pos (n, g)) -> Is_suc (n, Suc (Zero, g), One g)

(* The direction of a singleton dimension. *)
let singleton_dir : type k. k is_singleton -> Dir.wrapped = fun (One g) -> Wrap g

let zero_nonsingleton : type c. D.zero is_singleton -> c = function
  | _ -> .

(* A singleton dimension together with the arity of its direction. *)
type (_, _) singleton_len =
  | Singleton_len : ('g, 'l) Endpoints.len -> ((D.zero, 'g) D.suc, 'l) singleton_len

type _ has_singleton_len = Has_singleton_len : ('k, 'l) singleton_len -> 'k has_singleton_len

let singleton_len : type k. k is_singleton -> k has_singleton_len =
 fun (One g) ->
  let (Len l) = Endpoints.arity g in
  Has_singleton_len (Singleton_len l)

let singleton_len_out : type k l. (k, l) singleton_len -> l N.t =
 fun (Singleton_len l) -> Endpoints.len l

(* The direction of a dimension that consists of a single one. *)
let singleton_of_dim : type k. k D.t -> k is_singleton option =
 fun k ->
  match D.compare_zero k with
  | Zero -> None
  | Pos p -> (
      let (Is_suc (n, n_1, one)) = suc_pos p in
      match D.compare_zero n with
      | Pos _ -> None
      | Zero ->
          let Eq = D.plus_uniq n_1 (D.zero_plus (D.plus_right n_1)) in
          Some one)
