open Util

(* The endpoints of a direction of parametricity.  Each direction has its own arity, which is determined by its type (see Dir.len). *)

type ('g, 'l) len = ('g, 'l) Dir.len
type 'g has_len = 'g Dir.has_len = Len : ('g, 'l) len -> 'g has_len

(* An endpoint of a direction: its arity and an index into it. *)
type ('g, 'l) t = ('g, 'l) len * 'l N.index

let arity : type g. g D.G.t -> g has_len = Dir.len_of
let uniq : type g l1 l2. (g, l1) len -> (g, l2) len -> (l1, l2) Eq.t = Dir.uniq
let len : type g l. (g, l) len -> l N.t = Dir.len_out

(* The arity of the static direction, if higher observational type theory with its fibrancy is active, which it is except while bootstrapping it (and in some white-box tests). *)
let hott : unit -> (Dir.hott, N.two) len option =
 fun () -> if Dir.hott_on () then Some Dir.hott_len else None

(* Whether all the directions are internal.  If not, the mode theory's parametric locker is used for degeneracies in the external ones (see Modalcell.parametric_locker), which all share it. *)
let internal () = List.for_all (fun (Dir.Wrap d) -> Dir.internal d) (Dir.all ())

(* Since 'indices' is called at every branch node of the generic cube and tube traversals, and rebuilding it is quadratic in the arity, we memoize it per direction. *)
type indices_cache = Indices : ('g, 'l) len * (('g, 'l) t, 'l) Bwv.t -> indices_cache

let indices_cache : indices_cache list ref = ref []

let indices : type g l. (g, l) len -> ((g, l) t, l) Bwv.t =
 fun l ->
  let rec lookup = function
    | [] ->
        let ixs = Bwv.map (fun i -> (l, i)) (Bwv.all_indices (len l)) in
        indices_cache := Indices (l, ixs) :: !indices_cache;
        ixs
    | Indices (l', ixs) :: rest -> (
        match Dir.compare (Dir.len_dir l') (Dir.len_dir l) with
        | Eq ->
            let Eq = uniq l l' in
            ixs
        | Neq -> lookup rest) in
  lookup !indices_cache

(* Endpoints are written as digits, counting down from the arity minus one to zero, with the arity itself denoting the "middle", i.e. no endpoint. *)

let subscripts = [| "₀"; "₁"; "₂"; "₃"; "₄"; "₅"; "₆"; "₇"; "₈"; "₉" |]
let digit ~unicode j = if unicode then subscripts.(j) else string_of_int j

let to_string : type g l. ?unicode:bool -> (g, l) t -> string =
 fun ?(unicode = false) (l, i) -> digit ~unicode (N.to_int (len l) - N.int_of_index i - 1)

let mid_to_string : type g. ?unicode:bool -> g D.G.t -> string =
 fun ?(unicode = false) g ->
  let (Len l) = arity g in
  digit ~unicode (N.to_int (len l))

let of_char : type g l. (g, l) len -> char -> ((g, l) t option, unit) result =
 fun l c ->
  try
    let i = N.to_int (len l) - (int_of_char c - int_of_char '0') in
    if i = 0 then Ok None
    else
      match N.index_of_int (len l) (i - 1) with
      | Some j -> Ok (Some (l, j))
      | None -> Error ()
  with Failure _ -> Error ()

let is_nullary : type g. g D.G.t -> bool =
 fun g ->
  let (Len l) = arity g in
  match len l with
  | N.Nat Zero -> true
  | N.Nat (Suc _) -> false

(* A dimension is totally nullary if all its directions have arity zero. *)
let rec totally_nullary : type a. a D.t -> bool = function
  | Word Zero -> true
  | Word (Suc (a, g)) -> is_nullary g && totally_nullary (Word a)
