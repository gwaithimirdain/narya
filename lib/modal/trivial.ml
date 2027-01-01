(* We define all the "generator" modules at top-level, but don't call the generation code until the "install" function, so that only one mode theory actually gets installed at runtime.  Thus, each generator module has to be parametrized over the results of generation of the previous ones. *)

open Dim

module TestmodeGen = struct
  let name = "Type"
  let nonparametric = D.Wrap D.zero
end

(* We don't need to generate any modalities; the identity automatically exists. *)

module Idcell (Testmode : Mode.Generated with module G := TestmodeGen) : Modalcell.Theory = struct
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

  (* Any two parallel 2-cells are equal. *)
  let locally_posetal = true

  let parametric_locker : type a. a Mode.t -> (a Modalcell.parametric_locker, string) Result.t =
   fun _ -> Error "trivial"

  let to_string : type a m n b. (a, m, n, b) Modalcell.t -> string =
   fun _ -> Modalcell.identity_name
end

let install () =
  let module Testmode = Mode.Generate (TestmodeGen) in
  Modalcell.choose_theory (module Idcell (Testmode) : Modalcell.Theory);
  Gennames.set_slots
    { mode_slots = [ Mode.slot Testmode.mode ]; modality_slots = []; cell_slots = [] }
