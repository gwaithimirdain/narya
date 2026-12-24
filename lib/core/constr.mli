open Dim

module Constr : sig
  type t

  val compare : t -> t -> int
end

type t = Constr.t
type label = t * string list

val label_of_pbij : t -> ('n, 's, 'i, 'r) pbij -> label
val label : t -> ('n, 's, 'i) insertion -> label
val suffix_to_string : string list -> string
val label_to_string : label -> string
val intern : string -> t

module Map : module type of Map.Make (Constr)

val to_string : t -> string
