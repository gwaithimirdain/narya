open Util
open Deg
open Perm
open Face

(* If the arity of every degenerated direction is at least one, a degeneracy has a section that's a non-strict face, choosing the last endpoint of each degenerated direction. *)
let rec section_of_deg : type m n. (m, n) deg -> (n, m) face option =
 fun s ->
  let open Monad.Ops (Monad.Maybe) in
  match dom_deg s with
  | Word Zero ->
      let Eq = deg_zero_dom s in
      return (Face (Zero, Zero))
  | Word (Suc (_, g_dom)) -> (
      match deg_coresidual s Now with
      | Coresidual_zero s' -> (
          let (Len l) = Endpoints.arity g_dom in
          match Endpoints.len l with
          | N.Nat (Suc _) ->
              let* (Face (f, p)) = section_of_deg s' in
              return (Face (End (f, g_dom, (l, Top)), p))
          | N.Nat Zero -> None)
      | Coresidual_suc (s', i) ->
          let* (Face (f, p)) = section_of_deg s' in
          return (Face (Mid (f, g_dom), Suc (p, g_dom, i))))
