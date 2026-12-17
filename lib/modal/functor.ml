open Dim

module type Variant = sig
  type nonparametric

  val nonparametric : nonparametric D.t
  val name : string
end

module Ordinary = struct
  type nonparametric = D.zero

  let nonparametric = D.zero
  let name = "functor"
end

module Discrete (N : Mode.Nonparametric) = struct
  type nonparametric = N.nonparametric

  let nonparametric = N.nonparametric
  let name = "discrete functor"
end

module DomGen (V : Variant) = struct
  let name = "DomType"

  type nonparametric = V.nonparametric

  let nonparametric = V.nonparametric
end

module CodGen = struct
  let name = "CodType"

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module FunctorGen
    (V : Variant)
    (DomMode : Mode.Generated with module G := DomGen(V))
    (CodMode : Mode.Generated with module G := CodGen) =
struct
  type src = DomMode.t
  type tgt = CodMode.t

  let src = DomMode.mode
  let tgt = CodMode.mode
  let name = "○"

  (* ○ is not a left adjoint. *)
  let transparency = `Singleton

  type nonparametric = V.nonparametric

  let nonparametric = V.nonparametric
end

module Functorcell
    (V : Variant)
    (DomMode : Mode.Generated with module G := DomGen(V))
    (CodMode : Mode.Generated with module G := CodGen)
    (Functor : Modality.Generated with module G := FunctorGen(V)(DomMode)(CodMode)) :
  Modalcell.Theory = struct
  let sinister : type a f b. (a, f, b) Modality.t -> (a, f, b) Modalcell.sinister option = function
    | Path (Zero, mode) -> Some (Modalcell.id_sinister mode)
    | _ -> None

  let compare : type a m n b. (a, m, n, b) Modalcell.t -> (a, m, n, b) Modalcell.t -> bool =
   fun _ _ -> true

  let find_unique : type a m n b.
      (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) Modalcell.t option =
   fun x y ->
    match Modality.compare x y with
    | Eq -> Some (Modalcell.id x)
    | Neq -> None

  (* Since the theory is locally posetal and find_unique decides whether there is a cell, it finds all of them. *)
  let find_all m n = Some (Option.to_list (find_unique m n))

  let parametric_locker : type a. a Mode.t -> (a Modalcell.parametric_locker, string) Result.t =
   fun _ -> Error "functor"

  let to_string : type a m n b. (a, m, n, b) Modalcell.t -> string = fun _ -> "id"
end

let install (module V : Variant) () =
  let module Dom = DomGen (V) in
  let module DomMode = Mode.Generate (Dom) in
  let module CodMode = Mode.Generate (CodGen) in
  let module CircGen = FunctorGen (V) (DomMode) (CodMode) in
  let module Functor = Modality.Generate (CircGen) in
  Modalcell.choose_theory (module Functorcell (V) (DomMode) (CodMode) (Functor) : Modalcell.Theory);
  Gennames.set_slots
    {
      mode_slots = [ Mode.slot DomMode.mode; Mode.slot CodMode.mode ];
      modality_slots = [ Modality.gen_slot Functor.modality ];
      cell_slots = [];
    }
