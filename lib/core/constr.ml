open Dim

module Constr = struct
  type t = string

  let compare (x : t) (y : t) = compare x y
end

type t = Constr.t

(* A constructor of a higher-dimensional datatype is labeled by its name along with a suffix.  In an application of the constructor the suffix represents an insertion of its intrinsic dimension into the dimension of the datatype, and in a match it represents a partial bijection between them.  For an ordinary constructor the suffix is empty. *)
type label = t * string list

let label_of_pbij (c : t) (pbij : ('n, 's, 'i, 'r) pbij) : label = (c, strings_of_pbij pbij)
let label (c : t) (ins : ('n, 's, 'i) insertion) : label = label_of_pbij c (pbij_of_ins ins)
let intern (str : string) : t = str

module Map = Map.Make (Constr)

let to_string (c : t) : string = c

let suffix_to_string (suffix : string list) : string =
  if List.exists (fun x -> String.length x > 1) suffix then ".." ^ String.concat "." suffix
  else "." ^ String.concat "" suffix

(* Display a label.  An ordinary constructor is displayed without its final dot. *)
let label_to_string ((c, suffix) : label) : string =
  match suffix with
  | [] -> c
  | _ -> c ^ suffix_to_string suffix ^ "."
