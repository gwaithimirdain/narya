open Dim

(* A "coreflector functor" has two modes DomType and CodType, each with a coreflector ♭ (an idempotent comonad), and a functor ○ : DomType → CodType between them that preserves the coreflector:

     ♭ : DomType → DomType     ♭ : CodType → CodType     ○ : DomType → CodType

   with ○♭ ≅ ♭○ (both : DomType → CodType), compatibly with the counits.  The two coreflectors have the same default name, as do their counits and comultiplications, so this theory exercises the overloading of generator names, which are resolved by their source or target mode.  The theory is locally posetal.

   The reductions are ♭♭ ≅ ♭ (at either mode) and ♭○ ≅ ○♭, which moves a ♭ through ○ towards the source.  So the normal forms are 1 and ♭ at each mode, and ○ and ○♭ from DomType to CodType.  Prepending a generator (on the source side) to a normal form fires at most one reduction and leaves a normal form, so normalization proceeds one generator at a time with no cascading.

   The nonidentity 2-cells between normal forms are the two counits ♭ ⇒ 1 and the whiskering ○♭ ⇒ ○ of the counit at DomType by ○.  (The counit at CodType whiskered by ○, ♭○ ⇒ ○, equals the latter composed with the isomorphism ♭○ ≅ ○♭; this is what it means for the isomorphism to be compatible with the counits.) *)

module DomGen = struct
  let name = "DomType"
  let nonparametric = D.Wrap D.zero
end

module CodGen = struct
  let name = "CodType"
  let nonparametric = D.Wrap D.zero
end

(* The coreflector at a mode. *)
module FlatGen (M : sig
  type t

  val mode : t Mode.t
end) =
struct
  type src = M.t
  type tgt = M.t

  let src = M.mode
  let tgt = M.mode
  let name = "♭"

  (* ♭ is a coreflector, hence a right adjoint, so it preserves no more than the structure of a single-constructor datatype. *)
  let transparency = `Singleton
  let nonparametric = D.Wrap D.zero
end

module CircleGen
    (Dom : Mode.Generated with module G := DomGen)
    (Cod : Mode.Generated with module G := CodGen) =
struct
  type src = Dom.t
  type tgt = Cod.t

  let src = Dom.mode
  let tgt = Cod.mode
  let name = "○"

  (* ○ is not a left adjoint. *)
  let transparency = `Singleton
  let nonparametric = D.Wrap D.zero
end

module CoreflectorFunctorCells
    (Dom : Mode.Generated with module G := DomGen)
    (Cod : Mode.Generated with module G := CodGen)
    (FlatD : Modality.Generated with module G := FlatGen(Dom))
    (FlatC : Modality.Generated with module G := FlatGen(Cod))
    (Circle : Modality.Generated with module G := CircleGen(Dom)(Cod)) =
struct
  let dom = Dom.mode
  let cod = Cod.mode

  (* The generating modalities that we need by themselves. *)
  let flatd = Modality.of_gen FlatD.modality
  let flatc = Modality.of_gen FlatC.modality
  let circ = Modality.of_gen Circle.modality

  (* The composite modalities that we need.  A modality Path (Suc (Suc (Zero, X), Y), tgt) applies Y first (source side) and then X, i.e. it is X ∘ Y.  So:
       flatflatd = ♭♭ : DomType → DomType,
       flatflatc = ♭♭ : CodType → CodType,
       circflat = ○♭ : DomType → CodType (the normal form),
       flatcirc = ♭○ : DomType → CodType. *)
  let flatflatd = Modality.Path (Suc (Suc (Zero, FlatD.modality), FlatD.modality), dom)
  let flatflatc = Modality.Path (Suc (Suc (Zero, FlatC.modality), FlatC.modality), cod)
  let circflat = Modality.Path (Suc (Suc (Zero, Circle.modality), FlatD.modality), cod)
  let flatcirc = Modality.Path (Suc (Suc (Zero, FlatC.modality), Circle.modality), cod)

  (* The generating 2-cells (source ⇒ target): the counit and comultiplication of each coreflector, and the isomorphism ♭○ ≅ ○♭ with an explicit inverse generator.  Since the theory is posetal, any parallel cells act identically, so it does not matter that these are freely generated rather than satisfying the comonad laws and being literally inverse.  Like the coreflectors, their counits and comultiplications have the same names at the two modes. *)
  let counitd_gen = Modalcell.generate "ε" flatd (Modality.id dom)
  let counitd = Modalcell.of_gen counitd_gen
  let comultd_gen = Modalcell.generate "Δ" flatd flatflatd
  let comultd = Modalcell.of_gen comultd_gen
  let counitc_gen = Modalcell.generate "ε" flatc (Modality.id cod)
  let counitc = Modalcell.of_gen counitc_gen
  let comultc_gen = Modalcell.generate "Δ" flatc flatflatc
  let comultc = Modalcell.of_gen comultc_gen
  let swap_gen = Modalcell.generate "α" flatcirc circflat
  let swap = Modalcell.of_gen swap_gen
  let swap_inv_gen = Modalcell.generate "α⁻¹" circflat flatcirc
  let swap_inv = Modalcell.of_gen swap_inv_gen

  (* The multiplications ♭♭ ⇒ ♭, by whiskering the counits on the source side, which are inverse to the comultiplications. *)
  let multd =
    Modalcell.prewhisker (Suc (Zero, FlatD.modality)) (Suc (Zero, FlatD.modality)) counitd flatd

  let multc =
    Modalcell.prewhisker (Suc (Zero, FlatC.modality)) (Suc (Zero, FlatC.modality)) counitc flatc

  (* The counit at DomType whiskered by ○ on the target side: ○ε : ○♭ ⇒ ○. *)
  let circ_counitd = Modalcell.postwhisker (Suc (Zero, FlatD.modality)) Zero circ counitd

  (* Only the identities are sinister: ♭ and ○ are not left adjoints. *)
  let sinister : type a f b. (a, f, b) Modality.t -> (a, f, b) Modalcell.sinister option = function
    | Path (Zero, mode) -> Some (Modalcell.id_sinister mode)
    | _ -> None

  (* Locally posetal: any two parallel 2-cells are equal. *)
  let compare : type a m n b. (a, m, n, b) Modalcell.t -> (a, m, n, b) Modalcell.t -> bool =
   fun _ _ -> true

  (* The 2-cell between two normal forms, if any (see the description at the top of the file). *)
  let bridge : type a p q b.
      (a, p, b) Modality.t -> (a, q, b) Modality.t -> (a, p, q, b) Modalcell.t option =
   fun m n ->
    match Modality.compare m n with
    | Eq -> Some (Modalcell.id m)
    | Neq -> (
        match
          ( Modality.compare m flatd,
            Modality.compare n (Modality.id dom),
            Modality.compare m flatc,
            Modality.compare n (Modality.id cod),
            Modality.compare m circflat,
            Modality.compare n circ )
        with
        | Eq, Eq, _, _, _, _ -> Some counitd (* ♭ ⇒ 1 at DomType *)
        | _, _, Eq, Eq, _, _ -> Some counitc (* ♭ ⇒ 1 at CodType *)
        | _, _, _, _, Eq, Eq -> Some circ_counitd (* ○♭ ⇒ ○ *)
        | _ -> None)

  (* The normalization of a modality: an isomorphic normal form together with the isomorphism (in both directions).  Every modality is isomorphic to exactly one normal form. *)
  type (_, _, _) normalize =
    | Normalize :
        ('a, 'nf, 'b) Modality.t * ('a, 'm, 'nf, 'b) Modalcell.t * ('a, 'nf, 'm, 'b) Modalcell.t
        -> ('a, 'm, 'b) normalize

  (* Prepend a generator g (on the source side, i.e. applied first) to an already-normalized modality, and renormalize.  If the source-most generator of the normal form is a ♭ and g is the same ♭, they merge; if it is the ♭ at CodType and g is ○, they swap, leaving ○♭ (the only normal form ending with the ♭ at CodType is that ♭ itself, so what precedes it is the identity).  Otherwise g·nf is itself normal.  We are given the isomorphisms g·rest ⇒ g·nf (g_to) and g·nf ⇒ g·rest (g_from) obtained by prewhiskering the sub-isomorphisms by g, and we postcompose the whiskered reduction cell. *)
  let prepend : type c gg a nf b gm.
      (c, gg, a) Modality.Gen.t ->
      (a, nf, b) Modality.t ->
      (c, gm, (nf, gg) Modality.suc, b) Modalcell.t ->
      (c, (nf, gg) Modality.suc, gm, b) Modalcell.t ->
      (c, gm, b) normalize =
   fun g nf g_to g_from ->
    let unreduced () = Normalize (Modality.suc nf g, g_to, g_from) in
    match nf with
    | Path (Suc (inner, h), nb) -> (
        let rest = Modality.Path (inner, nb) in
        match
          ( Modality.Gen.compare g FlatD.modality,
            Modality.Gen.compare h FlatD.modality,
            Modality.Gen.compare g FlatC.modality,
            Modality.Gen.compare h FlatC.modality,
            Modality.Gen.compare g Circle.modality )
        with
        | Eq, Eq, _, _, _ ->
            (* ♭♭ ≅ ♭ at DomType *)
            let reduce =
              Modalcell.hcomp
                (Suc (Suc (Zero, FlatD.modality), FlatD.modality))
                (Suc (Zero, FlatD.modality))
                (Modalcell.id rest) multd in
            let unreduce =
              Modalcell.hcomp
                (Suc (Zero, FlatD.modality))
                (Suc (Suc (Zero, FlatD.modality), FlatD.modality))
                (Modalcell.id rest) comultd in
            Normalize
              (Modalcell.vtgt reduce, Modalcell.vcomp reduce g_to, Modalcell.vcomp g_from unreduce)
        | _, _, Eq, Eq, _ ->
            (* ♭♭ ≅ ♭ at CodType *)
            let reduce =
              Modalcell.hcomp
                (Suc (Suc (Zero, FlatC.modality), FlatC.modality))
                (Suc (Zero, FlatC.modality))
                (Modalcell.id rest) multc in
            let unreduce =
              Modalcell.hcomp
                (Suc (Zero, FlatC.modality))
                (Suc (Suc (Zero, FlatC.modality), FlatC.modality))
                (Modalcell.id rest) comultc in
            Normalize
              (Modalcell.vtgt reduce, Modalcell.vcomp reduce g_to, Modalcell.vcomp g_from unreduce)
        | _, _, _, Eq, Eq ->
            (* ♭○ ≅ ○♭ *)
            let reduce =
              Modalcell.hcomp
                (Suc (Suc (Zero, FlatC.modality), Circle.modality))
                (Suc (Suc (Zero, Circle.modality), FlatD.modality))
                (Modalcell.id rest) swap in
            let unreduce =
              Modalcell.hcomp
                (Suc (Suc (Zero, Circle.modality), FlatD.modality))
                (Suc (Suc (Zero, FlatC.modality), Circle.modality))
                (Modalcell.id rest) swap_inv in
            Normalize
              (Modalcell.vtgt reduce, Modalcell.vcomp reduce g_to, Modalcell.vcomp g_from unreduce)
        | _ -> unreduced ())
    | Path (Zero, _) -> unreduced ()

  let rec normalize : type a m b. (a, m, b) Modality.t -> (a, m, b) normalize =
   fun md ->
    match md with
    | Path (Zero, mode) -> Normalize (Modality.id mode, Modalcell.id2 mode, Modalcell.id2 mode)
    | Path (Suc (inner, g), tgt) ->
        let (Normalize (nf, to_nf, from_nf)) = normalize (Path (inner, tgt)) in
        let g_to = Modalcell.prewhisker (Suc (Zero, g)) (Suc (Zero, g)) to_nf (Modality.of_gen g) in
        let g_from =
          Modalcell.prewhisker (Suc (Zero, g)) (Suc (Zero, g)) from_nf (Modality.of_gen g) in
        prepend g nf g_to g_from

  (* find_unique normalizes both modalities, looks up the bridge 2-cell between the normal forms, and composes with the isomorphisms. *)
  let find_unique : type a m n b.
      (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) Modalcell.t option =
   fun x y ->
    let (Normalize (_, xto, _)) = normalize x in
    let (Normalize (_, _, yfrom)) = normalize y in
    match bridge (Modalcell.vtgt xto) (Modalcell.vsrc yfrom) with
    | Some b -> Some (Modalcell.vcomp (Modalcell.vcomp yfrom b) xto)
    | None -> None

  (* Since the theory is locally posetal and find_unique decides whether there is a cell, it finds all of them. *)
  let find_all m n = Some (Option.to_list (find_unique m n))

  (* Any two parallel 2-cells are equal. *)
  let locally_posetal = true

  let parametric_locker : type a. a Mode.t -> (a Modalcell.parametric_locker, string) Result.t =
   fun _ -> Error "coreflector functor"

  let to_string : type a m n b. (a, m, n, b) Modalcell.t -> string =
   fun m ->
    "cell_"
    ^ string_of_int (Modality.length (Modalcell.vsrc m))
    ^ "_"
    ^ string_of_int (Modality.length (Modalcell.vtgt m))

  (* The theory of modality properties is nested inside the cells module, so that installing both theories instantiates this functor -- and in particular Modalcell.generate, which allocates fresh generating 2-cells -- only once. *)
  module Modalities : Modality.Theory = struct
    let tangible _ = true

    (* Transparency is computed from the normal form, so we expose the normalization. *)
    let normalize : type a m b. (a, m, b) Modality.t -> (a, b) Modality.wrapped =
     fun m ->
      let (Normalize (nf, _, _)) = normalize m in
      Modality.Wrap nf
  end
end

let install () =
  let module Dom = Mode.Generate (DomGen) in
  let module Cod = Mode.Generate (CodGen) in
  let module FlatD = Modality.Generate (FlatGen (Dom)) in
  let module FlatC = Modality.Generate (FlatGen (Cod)) in
  let module Circle = Modality.Generate (CircleGen (Dom) (Cod)) in
  let module Cells = CoreflectorFunctorCells (Dom) (Cod) (FlatD) (FlatC) (Circle) in
  Modalcell.choose_theory (module Cells : Modalcell.Theory);
  Modality.choose_theory (module Cells.Modalities : Modality.Theory);
  Gennames.set_slots
    {
      mode_slots = [ Mode.slot Dom.mode; Mode.slot Cod.mode ];
      modality_slots =
        [
          Modality.gen_slot FlatD.modality;
          Modality.gen_slot FlatC.modality;
          Modality.gen_slot Circle.modality;
        ];
      (* All the generating cells can be renamed.  The two directions of the isomorphism ♭○ ≅ ○♭ can even be given the same name, since neither of their vertical targets ○♭ and ♭○ is a suffix of the other. *)
      cell_slots =
        [
          Modalcell.slot Cells.counitd_gen;
          Modalcell.slot Cells.comultd_gen;
          Modalcell.slot Cells.counitc_gen;
          Modalcell.slot Cells.comultc_gen;
          Modalcell.slot Cells.swap_gen;
          Modalcell.slot Cells.swap_inv_gen;
        ];
    }
