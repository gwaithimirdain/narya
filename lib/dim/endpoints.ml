open Util

(* We parametrize over an abstract module specifying how many endpoints our cubes have.  Internally it just counts them with a stored natural number *)

type 'l len = 'l N.t
type wrapped = Wrap : 'l len -> wrapped
type 'l t = 'l len * 'l N.index

type data = {
  arity : wrapped;
  refl_string : string;
  refl_names : string list;
  internal : bool;
  hott : bool;
}

(* Restored if installing the type theory fails. *)
let data : data option ref = Rollback.ref None

let read () =
  match !data with
  | Some d -> d
  | None -> failwith "Endpoints.data not set"

let hott : unit -> N.two len option =
 fun () ->
  if (read ()).hott then
    let (Wrap arity) = (read ()).arity in
    match N.compare arity N.two with
    | Eq -> Some N.two
    | Neq -> None
  else None

let unary : unit -> N.one len option =
 fun () ->
  let (Wrap arity) = (read ()).arity in
  match N.compare arity N.one with
  | Eq -> Some N.one
  | Neq -> None

let set ~arity ~refl_char ~refl_names ~internal ~hott =
  let (Plus_something arity) = N.plus_of_int arity in
  let refl_string = String.make 1 refl_char in
  data := Some { arity = Wrap (Nat arity); refl_string; refl_names; internal; hott }

(* Once the fibrancy predicate has been bootstrapped, the rest of the bootstrap (the fibrancy of particular types) is checked with fibrancy active, so that the types it defines, such as the Σ-types used in the fibrancy of glue, are fibrant too. *)
let end_bootstrap () =
  match !data with
  | Some d -> data := Some { d with hott = true }
  | None -> ()

let wrapped () = (read ()).arity
let refl_string () = (read ()).refl_string
let refl_names () = (read ()).refl_names
let internal () = (read ()).internal

let uniq : type l1 l2. l1 len -> l2 len -> (l1, l2) Eq.t =
 fun l1 l2 ->
  match N.compare l1 l2 with
  | Eq -> Eq
  | _ -> raise (Failure "unexpected arity")

let len l = l

(* Since 'indices' is called at every branch node of the generic cube and tube traversals, and rebuilding it is quadratic in the arity, we memoize it per arity.  The cache is keyed by the length with N.compare, recomputing on a mismatch, so it remains correct even if different arities appear in one process. *)
type indices_cache = Indices : 'l len * ('l t, 'l) Bwv.t -> indices_cache

let indices_cache : indices_cache list ref = ref []

let indices : type l. l len -> (l t, l) Bwv.t =
 fun l ->
  let rec lookup = function
    | [] ->
        let ixs = Bwv.map (fun i -> (l, i)) (Bwv.all_indices (len l)) in
        indices_cache := Indices (l, ixs) :: !indices_cache;
        ixs
    | Indices (l', ixs) :: rest -> (
        match N.compare l' l with
        | Eq -> ixs
        | Neq -> lookup rest) in
  lookup !indices_cache

let subscripts = [| "₀"; "₁"; "₂"; "₃"; "₄"; "₅"; "₆"; "₇"; "₈"; "₉" |]

let to_string : type l. ?unicode:bool -> l t option -> string =
 fun ?(unicode = false) i ->
  let (Wrap l) = wrapped () in
  let j =
    match i with
    | Some i -> N.to_int (len l) - N.int_of_index (snd i) - 1
    | None -> N.to_int (len l) in
  if unicode then subscripts.(j) else string_of_int j

let of_char : type l. l len -> char -> (l t option, unit) result =
 fun l c ->
  try
    let i = N.to_int (len l) - (int_of_char c - int_of_char '0') in
    if i = 0 then Ok None
    else
      match N.index_of_int (len l) (i - 1) with
      | Some j -> Ok (Some (l, j))
      | None -> Error ()
  with Failure _ -> Error ()

(* A dimension is totally nullary if all its directions have arity zero.  Currently there is only one direction, so it suffices to test whether the overall arity is zero.  *)

let totally_nullary : type a. a D.t -> bool =
 fun _ ->
  let (Wrap l) = wrapped () in
  match len l with
  | N.Nat Zero -> true
  | N.Nat (Suc _) -> false
