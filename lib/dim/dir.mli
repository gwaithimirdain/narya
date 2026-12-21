(* Directions of parametricity: the generators of the free monoid of dimensions.  See dir.ml. *)

open Util

type hott
type _ t
type wrapped = Wrap : 'g t -> wrapped

val hott : hott t
val compare : 'a t -> 'b t -> ('a, 'b) Eq.compare

type ('g1, 'g2) apart

type (_, _) decision =
  | Same : ('g, 'g) decision
  | Distinct : ('g1, 'g2) apart -> ('g1, 'g2) decision

val decide : 'a t -> 'b t -> ('a, 'b) decision
val apart_irrefl : ('g, 'g) apart -> Empty.t

(* Arities *)

type ('g, 'l) len
type _ has_len = Len : ('g, 'l) len -> 'g has_len

val hott_len : (hott, N.two) len
val len_of : 'g t -> 'g has_len
val uniq : ('g, 'l1) len -> ('g, 'l2) len -> ('l1, 'l2) Eq.t
val len_out : ('g, 'l) len -> 'l N.t
val len_dir : ('g, 'l) len -> 'g t

(* The declared directions *)

type data = { letter : char; names : string list; internal : bool; discrete : bool }

val bootstrapping : bool ref
val set : hott:[ `Off | `Bootstrap | `On ] -> (data * int) list -> unit
val end_bootstrap : unit -> unit
val hott_on : unit -> bool
val letter : 'g t -> char
val names : 'g t -> string list
val internal : 'g t -> bool
val discrete : 'g t -> bool
val all : unit -> wrapped list
val of_letter : char -> wrapped option

module Map : sig
  module Key : sig
    type nonrec 'g t = 'g t
  end

  module Make : functor (F : Signatures.Fam2) ->
    Signatures.MAP with module Key := Key and module F := F
end
