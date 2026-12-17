open Util
open Singleton
open Deg
open Sface
open Cube
open Tube

(* The dimension of higher observational type theory, which consists of its static direction (see Dir). *)

type dim = (D.zero, Dir.hott) D.suc

let dim : dim D.t = D.singleton Dir.hott
let singleton : dim is_singleton = One Dir.hott

(* Whether a dimension contains the direction of higher observational type theory. *)
let rec occurs : type n. n D.t -> bool = function
  | Word Zero -> false
  | Word (Suc (n, g)) -> (
      match Dir.compare g Dir.hott with
      | Eq -> true
      | Neq -> occurs (Word n))

let sym : type b. (dim, dim, b) D.plus -> (b, b) deg =
 fun (Suc (Zero, _)) -> deg_suc (deg_suc (deg_zero D.zero) Dir.hott Now) Dir.hott (Later Now)

(* These return None while the fibrancy of higher observational type theory is not active, i.e. while bootstrapping it (see Endpoints.hott). *)
let faces : unit -> ((D.zero, dim) sface * (D.zero, dim) sface * (dim, N.two) singleton_len) option
    =
 fun () ->
  Option.map
    (fun two ->
      (End (Zero, Dir.hott, (two, Pop Top)), End (Zero, Dir.hott, (two, Top)), Singleton_len two))
    (Endpoints.hott ())

(* In these hand-built cubes, each leaf carries the bplus realizing its forwards decided word: a leaf reached after [d] Mid steps has decided word [cons deg (... nil)] ([d] times), realized by [Append_cons] applied [d] times to [Append_nil]. *)

let cube : type a. a -> a -> a -> (dim, a) CubeOf.t option =
 fun x0 x1 x2 ->
  Option.map
    (fun two ->
      CubeOf.Branch
        ( Dir.hott,
          two,
          Snoc (Snoc (Emp, Leaf (Append_nil, x0)), Leaf (Append_nil, x1)),
          Leaf (Append_cons Append_nil, x2) ))
    (Endpoints.hott ())

let tube : type a. a -> a -> (D.zero, dim, dim, a) TubeOf.t option =
 fun x0 x1 ->
  Option.map
    (fun two ->
      TubeOf.Branch
        (Dir.hott, two, Snoc (Snoc (Emp, Leaf (Append_nil, x0)), Leaf (Append_nil, x1)), Leaf D.zero))
    (Endpoints.hott ())

let cube2 : type a b.
    (dim, dim, b) D.plus -> a -> a -> a -> a -> a -> a -> a -> a -> a -> (b, a) CubeOf.t option =
 fun (Suc (Zero, _)) x00 x01 x02 x10 x11 x12 x20 x21 x22 ->
  Option.map
    (fun two ->
      CubeOf.Branch
        ( Dir.hott,
          two,
          Snoc
            ( Snoc
                ( Emp,
                  Branch
                    ( Dir.hott,
                      two,
                      Snoc (Snoc (Emp, Leaf (Append_nil, x00)), Leaf (Append_nil, x01)),
                      Leaf (Append_cons Append_nil, x02) ) ),
              Branch
                ( Dir.hott,
                  two,
                  Snoc (Snoc (Emp, Leaf (Append_nil, x10)), Leaf (Append_nil, x11)),
                  Leaf (Append_cons Append_nil, x12) ) ),
          Branch
            ( Dir.hott,
              two,
              Snoc
                (Snoc (Emp, Leaf (Append_cons Append_nil, x20)), Leaf (Append_cons Append_nil, x21)),
              Leaf (Append_cons (Append_cons Append_nil), x22) ) ))
    (Endpoints.hott ())

let tube12 : type a b.
    (dim, dim, b) D.plus -> a -> a -> a -> a -> a -> a -> (dim, dim, b, a) TubeOf.t option =
 fun (Suc (Zero, _)) x00 x01 x02 x10 x11 x12 ->
  Option.map
    (fun two ->
      TubeOf.Branch
        ( Dir.hott,
          two,
          Snoc
            ( Snoc
                ( Emp,
                  Branch
                    ( Dir.hott,
                      two,
                      Snoc (Snoc (Emp, Leaf (Append_nil, x00)), Leaf (Append_nil, x01)),
                      Leaf (Append_cons Append_nil, x02) ) ),
              Branch
                ( Dir.hott,
                  two,
                  Snoc (Snoc (Emp, Leaf (Append_nil, x10)), Leaf (Append_nil, x11)),
                  Leaf (Append_cons Append_nil, x12) ) ),
          Leaf dim ))
    (Endpoints.hott ())
