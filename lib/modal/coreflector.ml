open Util
open Dim

module type Variant = sig
  type nonparametric

  val nonparametric : nonparametric D.t
  val name : string
  val locker : bool
end

module Ordinary = struct
  type nonparametric = D.zero

  let nonparametric = D.zero
  let name = "coreflector"
  let locker = false
end

module Discrete = struct
  type nonparametric = D.one

  let nonparametric = D.one
  let name = "discrete coreflector"
  let locker = true
end

(* We define all the "generator" modules at top-level, but don't call the generation code until the "install" function, so that only one mode theory actually gets installed at runtime.  Thus, each generator module has to be parametrized over the results of generation of the previous ones. *)

module TestmodeGen = struct
  let name = ref "Type"

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module CoreflectorGen (V : Variant) (Testmode : Mode.Generated with module G := TestmodeGen) =
struct
  type src = Testmode.t
  type tgt = Testmode.t

  let src = Testmode.mode
  let tgt = Testmode.mode
  let name = ref "♭"

  type nonparametric = V.nonparametric

  let nonparametric = V.nonparametric
end

module CoreflectorCells
    (V : Variant)
    (Testmode : Mode.Generated with module G := TestmodeGen)
    (Coreflector : Modality.Generated with module G := CoreflectorGen(V)(Testmode)) =
struct
  let comonad = Modality.of_gen Coreflector.modality
  let counit = Modalcell.of_gen (Modalcell.generate "ε" comonad (Modality.id Testmode.mode))

  let comult =
    Modalcell.of_gen
      (Modalcell.generate "Δ" comonad
         (Path (Suc (Suc (Zero, Coreflector.modality), Coreflector.modality), Testmode.mode)))

  let sinister : type a f b. (a, f, b) Modality.t -> (a, f, b) Modalcell.sinister option = function
    | Path (Zero, mode) -> Some (Modalcell.id_sinister mode)
    | _ -> None

  let compare : type a m n b. (a, m, n, b) Modalcell.t -> (a, m, n, b) Modalcell.t -> bool =
   fun _ _ -> true

  let rec find_unique : type a m n b.
      (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) Modalcell.t option =
   fun x y ->
    let open Monad.Ops (Monad.Maybe) in
    match (x, y) with
    | Path (Zero, _), Path (Zero, _) -> Some (Modalcell.id x)
    | Path (Suc (m, g), mode), Path (Zero, _) -> (
        match Modality.Gen.compare g Coreflector.modality with
        | Eq ->
            let* x = find_unique (Path (m, mode)) y in
            Some (Modalcell.hcomp (Suc (Zero, g)) Zero x counit)
        | Neq -> None)
    | Path (Zero, _), Path (Suc (_, _), _) -> None
    | Path (Suc (m, g), mmode), Path (Suc (Suc (n, k), h), nmode) -> (
        match
          ( Modality.Gen.compare g Coreflector.modality,
            Modality.Gen.compare k Coreflector.modality,
            Modality.Gen.compare h Coreflector.modality )
        with
        | Eq, Eq, Eq -> (
            match find_unique (Path (m, mmode)) (Path (n, nmode)) with
            | Some c -> Some (Modalcell.hcomp (Suc (Zero, g)) (Suc (Suc (Zero, k), h)) c comult)
            | None ->
                (* Otherwise the cell might have to comultiply into more than two ♭s, so we comultiply the first one and continue.  Since every nonempty word is isomorphic to ♭, this always succeeds eventually if x is nonempty. *)
                let step =
                  Modalcell.hcomp
                    (Suc (Zero, h))
                    (Suc (Suc (Zero, k), h))
                    (Modalcell.id (Path (n, nmode)))
                    comult in
                let* c = find_unique x (Path (Suc (n, h), nmode)) in
                Some (Modalcell.vcomp step c))
        | _ -> None)
    | Path (Suc (m, g), mmode), Path (Suc (n, h), nmode) -> (
        match Modality.Gen.compare g h with
        | Eq ->
            let* x = find_unique (Path (m, mmode)) (Path (n, nmode)) in
            Some (Modalcell.prewhisker (Suc (Zero, g)) (Suc (Zero, h)) x (Modality.of_gen g))
        | Neq -> None)

  (* Since the theory is locally posetal and find_unique decides whether there is a cell, it finds all of them. *)
  let find_all m n = Some (Option.to_list (find_unique m n))

  let parametric_locker : type a. a Mode.t -> (a Modalcell.parametric_locker, string) Result.t =
   fun m ->
    if V.locker then
      match Mode.compare m Testmode.mode with
      | Eq -> Ok (Modalcell.Locker (comonad, counit))
      | Neq -> Ok (Locker (Modality.id m, Id (Modality.id m)))
    else Error "coreflector"

  let to_string : type a m n b. (a, m, n, b) Modalcell.t -> string =
   fun m ->
    "ε_"
    ^ string_of_int (Modality.length (Modalcell.vsrc m))
    ^ "_"
    ^ string_of_int (Modality.length (Modalcell.vtgt m))
end

let install (module V : Variant) modes modalities modalcells transparencies =
  (match modalcells with
  | [] -> ()
  | _ -> failwith ("wrong number of modal cell names for " ^ V.name ^ " mode theory"));
  (match modes with
  | [ ty ] -> TestmodeGen.name := ty
  | [] -> ()
  | _ -> failwith ("wrong number of mode names for " ^ V.name ^ " mode theory"));
  let module Testmode = Mode.Generate (TestmodeGen) in
  let module Flat = CoreflectorGen (V) (Testmode) in
  (match modalities with
  | [ flat ] -> Flat.name := flat
  | [] -> ()
  | _ -> failwith ("wrong number of modality names for " ^ V.name ^ " mode theory"));
  Modality.set_one_char true modalities;
  let module Coreflector = Modality.Generate (Flat) in
  (* ♭ is a coreflector, hence a right adjoint, so it preserves no more than the structure of a single-constructor datatype. *)
  Modality.set_transparency transparencies Coreflector.modality `Singleton;
  Modalcell.choose_theory (module CoreflectorCells (V) (Testmode) (Coreflector) : Modalcell.Theory)
