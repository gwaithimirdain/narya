open Util
open Dim

(* A functor into a coreflector: two modes DomType and CodType, a modality ϕ : DomType → CodType, and an idempotent comonad (coreflector) ♭ on CodType.  The modalities are the identities, the words ♭ⁿ on CodType, and the words ♭ⁿϕ from DomType to CodType.  There are no generating 2-cells involving ϕ, so the 2-cells between ♭ᵐϕ and ♭ⁿϕ are those between ♭ᵐ and ♭ⁿ whiskered by ϕ, and the theory is locally posetal like coreflector. *)

(* We define all the "generator" modules at top-level, but don't call the generation code until the "install" function, so that only one mode theory actually gets installed at runtime.  Thus, each generator module has to be parametrized over the results of generation of the previous ones. *)

module DomGen = struct
  let name = Util.Rollback.ref "DomType"

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module CodGen = struct
  let name = Util.Rollback.ref "CodType"

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module PhiGen
    (DomMode : Mode.Generated with module G := DomGen)
    (CodMode : Mode.Generated with module G := CodGen) =
struct
  type src = DomMode.t
  type tgt = CodMode.t

  let src = DomMode.mode
  let tgt = CodMode.mode
  let name = Util.Rollback.ref "ϕ"

  (* ϕ is not a left adjoint. *)
  let transparency = `Singleton

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module FlatGen (CodMode : Mode.Generated with module G := CodGen) = struct
  type src = CodMode.t
  type tgt = CodMode.t

  let src = CodMode.mode
  let tgt = CodMode.mode
  let name = Util.Rollback.ref "♭"

  (* ♭ is a coreflector, hence a right adjoint, so it preserves no more than the structure of a single-constructor datatype. *)
  let transparency = `Singleton

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module FunctorCoreflectorCells
    (DomMode : Mode.Generated with module G := DomGen)
    (CodMode : Mode.Generated with module G := CodGen)
    (Phi : Modality.Generated with module G := PhiGen(DomMode)(CodMode))
    (Flat : Modality.Generated with module G := FlatGen(CodMode)) =
struct
  let comonad = Modality.of_gen Flat.modality
  let counit = Modalcell.of_gen (Modalcell.generate "ε" comonad (Modality.id CodMode.mode))

  let comult =
    Modalcell.of_gen
      (Modalcell.generate "Δ" comonad
         (Path (Suc (Suc (Zero, Flat.modality), Flat.modality), CodMode.mode)))

  let sinister : type a f b. (a, f, b) Modality.t -> (a, f, b) Modalcell.sinister option = function
    | Path (Zero, mode) -> Some (Modalcell.id_sinister mode)
    | _ -> None

  let compare : type a m n b. (a, m, n, b) Modalcell.t -> (a, m, n, b) Modalcell.t -> bool =
   fun _ _ -> true

  (* The cell between two words in ♭ alone, as in the coreflector mode theory. *)
  let rec find_flat : type a m n b.
      (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) Modalcell.t option =
   fun x y ->
    let open Monad.Ops (Monad.Maybe) in
    match (x, y) with
    | Path (Zero, _), Path (Zero, _) -> Some (Modalcell.id x)
    | Path (Suc (m, g), mode), Path (Zero, _) -> (
        match Modality.Gen.compare g Flat.modality with
        | Eq ->
            let* x = find_flat (Path (m, mode)) y in
            Some (Modalcell.hcomp (Suc (Zero, g)) Zero x counit)
        | Neq -> None)
    | Path (Zero, _), Path (Suc (_, _), _) -> None
    | Path (Suc (m, g), mmode), Path (Suc (Suc (n, k), h), nmode) -> (
        match
          ( Modality.Gen.compare g Flat.modality,
            Modality.Gen.compare k Flat.modality,
            Modality.Gen.compare h Flat.modality )
        with
        | Eq, Eq, Eq -> (
            match find_flat (Path (m, mmode)) (Path (n, nmode)) with
            | Some c -> Some (Modalcell.hcomp (Suc (Zero, g)) (Suc (Suc (Zero, k), h)) c comult)
            | None ->
                (* Otherwise the cell might have to comultiply into more than two ♭s, so we comultiply the first one and continue.  Since every nonempty word is isomorphic to ♭, this always succeeds eventually if x is nonempty. *)
                let step =
                  Modalcell.hcomp
                    (Suc (Zero, h))
                    (Suc (Suc (Zero, k), h))
                    (Modalcell.id (Path (n, nmode)))
                    comult in
                let* c = find_flat x (Path (Suc (n, h), nmode)) in
                Some (Modalcell.vcomp step c))
        | _ -> None)
    | Path (Suc (m, g), mmode), Path (Suc (n, h), nmode) -> (
        match Modality.Gen.compare g h with
        | Eq ->
            let* x = find_flat (Path (m, mmode)) (Path (n, nmode)) in
            Some (Modalcell.prewhisker (Suc (Zero, g)) (Suc (Zero, h)) x (Modality.of_gen g))
        | Neq -> None)

  (* A word out of DomType other than the identity has ϕ as its source-most generator, followed by a word in ♭ alone; since no generating 2-cell involves ϕ, a cell between two such words is a cell between their ♭-parts whiskered by ϕ.  All other words are in ♭ alone. *)
  let find_unique : type a m n b.
      (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) Modalcell.t option =
   fun x y ->
    let open Monad.Ops (Monad.Maybe) in
    match (x, y) with
    | Path (Suc (m, g), mmode), Path (Suc (n, h), nmode) -> (
        match (Modality.Gen.compare g Phi.modality, Modality.Gen.compare g h) with
        | Eq, Eq ->
            let* c = find_flat (Path (m, mmode)) (Path (n, nmode)) in
            Some (Modalcell.prewhisker (Suc (Zero, g)) (Suc (Zero, h)) c (Modality.of_gen g))
        | _ -> find_flat x y)
    | _ -> find_flat x y

  (* Since the theory is locally posetal and find_unique decides whether there is a cell, it finds all of them. *)
  let find_all m n = Some (Option.to_list (find_unique m n))

  let parametric_locker : type a. a Mode.t -> (a Modalcell.parametric_locker, string) Result.t =
   fun _ -> Error "functor to coreflector"

  let to_string : type a m n b. (a, m, n, b) Modalcell.t -> string =
   fun m ->
    "ε_"
    ^ string_of_int (Modality.length (Modalcell.vsrc m))
    ^ "_"
    ^ string_of_int (Modality.length (Modalcell.vtgt m))
end

let install modes modalities modalcells =
  (match modalcells with
  | [] -> ()
  | _ -> failwith "wrong number of modal cell names for functor to coreflector mode theory");
  (match modes with
  | [ dom; cod ] ->
      DomGen.name := dom;
      CodGen.name := cod
  | [] -> ()
  | _ -> failwith "wrong number of mode names for functor to coreflector mode theory");
  let module DomMode = Mode.Generate (DomGen) in
  let module CodMode = Mode.Generate (CodGen) in
  let module PhiG = PhiGen (DomMode) (CodMode) in
  let module FlatG = FlatGen (CodMode) in
  (match modalities with
  | [ phi; flat ] ->
      PhiG.name := phi;
      FlatG.name := flat
  | [] -> ()
  | _ -> failwith "wrong number of modality names for functor to coreflector mode theory");
  Modality.set_one_char true modalities;
  let module Phi = Modality.Generate (PhiG) in
  let module Flat = Modality.Generate (FlatG) in
  Modalcell.choose_theory
    (module FunctorCoreflectorCells (DomMode) (CodMode) (Phi) (Flat) : Modalcell.Theory)
