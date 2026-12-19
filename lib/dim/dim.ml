module D = D

let is_pos : type n. n D.t -> bool = function
  | Word Zero -> false
  | Word (Suc _) -> true

module Dir = Dir
module Endpoints = Endpoints
include Singleton
include Deg
include Perm
include Sface
include Cube
include Tface
include Tube
include Icube
include Face
include Section
include Op
include Insertion
include Shuffle
include Pbij
include Except
module Hott = Hott

(* The word of directions that the installed mode theory is discrete in. *)
let discrete_dims () : D.wrapped =
  List.fold_left
    (fun (D.Wrap w) (Dir.Wrap g) -> if Dir.discrete g then D.Wrap (D.suc w g) else D.Wrap w)
    (D.Wrap D.zero) (Dir.all ())

type any_dim = Any : 'n D.t -> any_dim

(* A dimension is written like a degeneracy of a zero-dimensional thing, by the letters of its directions. *)
let dim_of_string : string -> any_dim option =
 fun str ->
  match Option.bind (deg_spec_of_string str) deg_of_spec with
  | Some (Any_deg s) -> Some (Any (dom_deg s))
  | None -> None

let string_of_dim : type n. n D.t -> string = fun n -> string_of_deg (deg_zero n)

(* ********** Special generators ********** *)

(* The generating symmetry of two directions, which can be any directions, so its specification is just the permutation. *)
let sym_spec : deg_spec = [ Num 2; Num 1 ]

let sym : type g. g D.G.t -> ((D.zero, g) D.suc, g) D.suc deg_to =
 fun g -> To (deg_suc (deg_suc (deg_zero D.zero) g Now) g (Later Now))

(* The degeneracies that have names: each direction can have names for its reflexivity degeneracy (the first is the one used on terms, the second (if any) on types, and the third (if any) on functions), and there is the symmetry. *)
let deg_of_name : string -> deg_spec option =
 fun str ->
  match List.find_opt (fun (Dir.Wrap g) -> List.mem str (Dir.names g)) (Dir.all ()) with
  | Some g -> Some [ Dirn g ]
  | None -> if str = "sym" then Some sym_spec else None

(* If all the directions in a dimension are the same, return it. *)
let uniform_dir : type a. a D.t -> Dir.wrapped option =
 fun a ->
  let rec go : type a g. g Dir.t -> a D.t -> bool =
   fun g -> function
     | Word Zero -> true
     | Word (Suc (a, h)) -> (
         match Dir.compare g h with
         | Eq -> go g (Word a)
         | Neq -> false) in
  match a with
  | Word Zero -> None
  | Word (Suc (a', g)) -> if go g (Word a') then Some (Wrap g) else None

(* A degeneracy with zero codomain is an iterated reflexivity: it degenerates a zero-dimensional term to some dimension k, which the user can write as k iterated applications of a reflexivity name, like "refl (refl x)" or "Id (Id X)", as long as all the directions are the same.  We display it that way only when k is at most the caller-supplied maximum, which the user configures with the "display degeneracy names" command; otherwise we fall back on the superscript notation.  Thus name_of_deg returns the number of times its name should be applied, along with that name. *)
let name_of_deg : type a b.
    sort:[ `Type | `Function | `Other ] * [ `Canonical | `Other ] ->
    max:int ->
    (a, b) deg ->
    (string * int) option =
 fun ~sort ~max s ->
  match D.compare_zero (cod_deg s) with
  | Zero -> (
      let k = D.length (dom_deg s) in
      if k < 1 || k > max then None
      else
        match uniform_dir (dom_deg s) with
        | None -> None
        | Some (Wrap g) -> (
            match (Dir.names g, sort) with
            | [], _ -> None
            | _ :: name :: _, (`Type, `Other) -> Some (name, k)
            | _ :: _ :: name :: _, (`Function, _) -> Some (name, k)
            | _, (`Type, `Canonical) -> None
            | name :: _, _ -> Some (name, k)))
  | Pos _ ->
      if
        List.exists
          (fun (Dir.Wrap g) ->
            let (To sg) = sym g in
            Option.is_some (deg_equal s sg))
          (Dir.all ())
      then Some ("sym", 1)
      else None
