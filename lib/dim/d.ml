open Util

(* We define "dimensions" to be words in the directions of parametricity (see Dir), i.e. elements of the free monoid they generate.  In the interface we expose only that they are a type-level monoid with some extra structure.  Thus, the implementation is parametric over a specification of dimensions and their operators.  *)

include Word.MakeDecidable (Dir)

(* Re-export the generator module so consumers can refer to ['g D.G.t]. *)
module G = Dir

(* The dimension consisting of a single direction. *)
let singleton : type g. g G.t -> (zero, g) suc t = fun g -> suc zero g

(* The insertion at a given position (counted from the outside) of a dimension, if there is one. *)
let insert_of_int : type bsuc. bsuc t -> int -> bsuc insert_into option =
 fun n x ->
  if x < 0 then None
  else
    let rec drop : type a. int -> a Seq.t -> a Seq.t =
     fun k s ->
      if k <= 0 then s
      else
        match s () with
        | Seq.Nil -> s
        | Seq.Cons (_, t) -> drop (k - 1) t in
    match drop x (all_inserts n) () with
    | Seq.Nil -> None
    | Seq.Cons (i, _) -> Some i
