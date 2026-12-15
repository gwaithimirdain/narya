open Dim

(* A "functor to a coreflection" has three modes DomType, CodType, and Disc, and three generating modalities

     □ : CodType → Disc     △ : Disc → DomType     ○ : DomType → CodType

   forming a cycle, such that the composite ○△ : Disc → CodType is left adjoint to □, and this adjunction is a coreflection: its unit η : 1_Disc ⇒ □○△ is an isomorphism (i.e. ○△ is fully faithful).  The theory is locally posetal.

   The only reduction is □○△ ≅ 1_Disc, which cancels a consecutive (△, ○, □) in application order.  A word in the generators is a path around the cycle, and it contains such a segment as soon as it passes through Disc with at least three more generators to apply; so the normal forms are the words of length at most 2, together with ○△□ : CodType → CodType, △□○ : DomType → DomType, and ○△□○ : DomType → CodType.  Cancelling the source-most segment of a word whose tail is normal leaves a normal word (a suffix of a normal word), so normalization proceeds one generator at a time with no cascading.

   The nonidentity 2-cells between normal forms are the counit ε : ○△□ ⇒ 1_CodType and its whiskering ε○ : ○△□○ ⇒ ○.  (In particular there is no cell between △□○ and 1_DomType: the whiskering △□ε○ is a cell from △□○△□○ ≅ △□○ to △□○, which is the identity by a triangle identity, since □ε is inverse to η□.) *)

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

module DiscGen = struct
  let name = Util.Rollback.ref "Disc"

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module BoxGen
    (Cod : Mode.Generated with module G := CodGen)
    (Disc : Mode.Generated with module G := DiscGen) =
struct
  type src = Cod.t
  type tgt = Disc.t

  let src = Cod.mode
  let tgt = Disc.mode
  let name = Util.Rollback.ref "□"

  (* □ is a right adjoint. *)
  let transparency = `Singleton

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module TriangleGen
    (Disc : Mode.Generated with module G := DiscGen)
    (Dom : Mode.Generated with module G := DomGen) =
struct
  type src = Disc.t
  type tgt = Dom.t

  let src = Disc.mode
  let tgt = Dom.mode
  let name = Util.Rollback.ref "△"

  (* △ is not by itself a left adjoint, only the composite ○△ is; and since the transparency of a composite is the minimum of those of its factors, ○△ gets only the transparency of a bare functor. *)
  let transparency = `Singleton

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module CircleGen
    (Dom : Mode.Generated with module G := DomGen)
    (Cod : Mode.Generated with module G := CodGen) =
struct
  type src = Dom.t
  type tgt = Cod.t

  let src = Dom.mode
  let tgt = Cod.mode
  let name = Util.Rollback.ref "○"

  (* ○ is not by itself a left adjoint. *)
  let transparency = `Singleton

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module FunctorToCoreflectionCells
    (Dom : Mode.Generated with module G := DomGen)
    (Cod : Mode.Generated with module G := CodGen)
    (Disc : Mode.Generated with module G := DiscGen)
    (Box : Modality.Generated with module G := BoxGen(Cod)(Disc))
    (Triangle : Modality.Generated with module G := TriangleGen(Disc)(Dom))
    (Circle : Modality.Generated with module G := CircleGen(Dom)(Cod)) =
struct
  let cod = Cod.mode
  let disc = Disc.mode

  (* The generating modalities that we need by themselves. *)
  let box = Modality.of_gen Box.modality
  let circ = Modality.of_gen Circle.modality

  (* The composite modalities that we need.  A modality Path (Suc (Suc (Zero, X), Y), tgt) applies Y first (source side) and then X, i.e. it is X ∘ Y.  So:
       circtri = ○△ : Disc → CodType (the left adjoint),
       boxcirctri = □○△ : Disc → Disc,
       circtribox = ○△□ : CodType → CodType,
       circtriboxcirc = ○△□○ : DomType → CodType. *)
  let circtri = Modality.Path (Suc (Suc (Zero, Circle.modality), Triangle.modality), cod)

  let boxcirctri =
    Modality.Path (Suc (Suc (Suc (Zero, Box.modality), Circle.modality), Triangle.modality), disc)

  let circtribox =
    Modality.Path (Suc (Suc (Suc (Zero, Circle.modality), Triangle.modality), Box.modality), cod)

  let circtriboxcirc =
    Modality.Path
      ( Suc
          (Suc (Suc (Suc (Zero, Circle.modality), Triangle.modality), Box.modality), Circle.modality),
        cod )

  (* The generating 2-cells (source ⇒ target).  The isomorphism □○△ ≅ id gets an explicit inverse generator; since the theory is posetal, any parallel cells act identically, so it does not matter that these are freely generated rather than literally inverse.
       counit : ○△□ ⇒ id_CodType
       unit : id_Disc ⇒ □○△ (iso)        unit_inv : □○△ ⇒ id_Disc
  *)
  let counit = Modalcell.of_gen (Modalcell.generate "ε" circtribox (Modality.id cod))
  let unit = Modalcell.of_gen (Modalcell.generate "η" (Modality.id disc) boxcirctri)
  let unit_inv = Modalcell.of_gen (Modalcell.generate "η⁻¹" boxcirctri (Modality.id disc))

  (* The counit whiskered by ○ on the source side: ε○ : ○△□○ ⇒ ○. *)
  let counit_circ =
    Modalcell.prewhisker (Suc (Zero, Circle.modality)) (Suc (Zero, Circle.modality)) counit circ

  (* A modality is sinister (a declared left adjoint) if it is the identity or ○△ (left adjoint to □). *)
  let sinister : type a f b. (a, f, b) Modality.t -> (a, f, b) Modalcell.sinister option =
   fun f ->
    match (Modality.compare_id f, Modality.compare f circtri) with
    | Eq, _ -> Some (Modalcell.id_sinister (Modality.src f))
    | _, Eq ->
        (* ○△ ⊣ □ *)
        Some
          (Sinister
             (Adjunction
                {
                  left = circtri;
                  right = box;
                  right_left = Suc (Suc (Zero, Circle.modality), Triangle.modality);
                  unit;
                  left_right = Suc (Zero, Box.modality);
                  counit;
                }))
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
          ( Modality.compare m circtribox,
            Modality.compare n (Modality.id cod),
            Modality.compare m circtriboxcirc,
            Modality.compare n circ )
        with
        | Eq, Eq, _, _ -> Some counit (* ○△□ ⇒ id *)
        | _, _, Eq, Eq -> Some counit_circ (* ○△□○ ⇒ ○ *)
        | _ -> None)

  (* The normalization of a modality: an isomorphic normal form together with the isomorphism (in both directions).  Every modality is isomorphic to exactly one normal form. *)
  type (_, _, _) normalize =
    | Normalize :
        ('a, 'nf, 'b) Modality.t * ('a, 'm, 'nf, 'b) Modalcell.t * ('a, 'nf, 'm, 'b) Modalcell.t
        -> ('a, 'm, 'b) normalize

  (* Prepend a generator g (on the source side, i.e. applied first) to an already-normalized modality, and renormalize.  The only reduction is □○△ ≅ id, which fires when g = △ is prepended to a normal form whose two source-most generators are ○ and then □; it removes them, leaving a suffix of a normal form, which is normal.  If it doesn't fire, then g·nf contains no □○△ and so is itself normal.  We are given the isomorphisms g·rest ⇒ g·nf (g_to) and g·nf ⇒ g·rest (g_from) obtained by prewhiskering the sub-isomorphisms by g, and we postcompose the whiskered reduction cell. *)
  let prepend : type c gg a nf b gm.
      (c, gg, a) Modality.Gen.t ->
      (a, nf, b) Modality.t ->
      (c, gm, (nf, gg) Modality.suc, b) Modalcell.t ->
      (c, (nf, gg) Modality.suc, gm, b) Modalcell.t ->
      (c, gm, b) normalize =
   fun g nf g_to g_from ->
    match nf with
    | Path (Suc (Suc (inner, h2), h1), nb) -> (
        match
          ( Modality.Gen.compare g Triangle.modality,
            Modality.Gen.compare h1 Circle.modality,
            Modality.Gen.compare h2 Box.modality )
        with
        | Eq, Eq, Eq ->
            (* □∘○∘△ ≅ 1_Disc *)
            let rest = Modality.Path (inner, nb) in
            let kill =
              Modalcell.hcomp
                (Suc (Suc (Suc (Zero, Box.modality), Circle.modality), Triangle.modality))
                Zero (Modalcell.id rest) unit_inv in
            let unkill =
              Modalcell.hcomp Zero
                (Suc (Suc (Suc (Zero, Box.modality), Circle.modality), Triangle.modality))
                (Modalcell.id rest) unit in
            Normalize (rest, Modalcell.vcomp kill g_to, Modalcell.vcomp g_from unkill)
        | _ -> Normalize (Modality.suc nf g, g_to, g_from))
    | _ -> Normalize (Modality.suc nf g, g_to, g_from)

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

  let parametric_locker : type a. a Mode.t -> (a Modalcell.parametric_locker, string) Result.t =
   fun _ -> Error "functor to coreflection"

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

let install modes modalities modalcells =
  (match modalcells with
  | [] -> ()
  | _ -> failwith "wrong number of modal cell names for functor to coreflection mode theory");
  (match modes with
  | [ dom; cod; disc ] ->
      DomGen.name := dom;
      CodGen.name := cod;
      DiscGen.name := disc
  | [] -> ()
  | _ -> failwith "wrong number of mode names for functor to coreflection mode theory");
  let module Dom = Mode.Generate (DomGen) in
  let module Cod = Mode.Generate (CodGen) in
  let module Disc = Mode.Generate (DiscGen) in
  let module Bx = BoxGen (Cod) (Disc) in
  let module Tri = TriangleGen (Disc) (Dom) in
  let module Circ = CircleGen (Dom) (Cod) in
  (match modalities with
  | [ box; tri; circ ] ->
      Bx.name := box;
      Tri.name := tri;
      Circ.name := circ
  | [] -> ()
  | _ -> failwith "wrong number of modality names for functor to coreflection mode theory");
  Modality.set_one_char true modalities;
  let module Box = Modality.Generate (Bx) in
  let module Triangle = Modality.Generate (Tri) in
  let module Circle = Modality.Generate (Circ) in
  let module Cells = FunctorToCoreflectionCells (Dom) (Cod) (Disc) (Box) (Triangle) (Circle) in
  Modalcell.choose_theory (module Cells : Modalcell.Theory);
  Modality.choose_theory (module Cells.Modalities : Modality.Theory)
