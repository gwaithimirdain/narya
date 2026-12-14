open Dim

(* A single mode Type with two endomodalities and no relation between them: a coreflector ♭ (an idempotent comonad, with counit ε♭ : ♭ ⇒ id and comultiplication Δ♭ : ♭ ⇒ ♭♭, which is an isomorphism), as in Coreflector, and a comonad □ (with counit ε□ : □ ⇒ id and comultiplication δ□ : □ ⇒ □□, not idempotent), as in Comonad.  The 2-category is the free product of those two theories: every 2-cell is built from these generators, and the only equations are those of each theory separately.

   Draw a 2-cell as a string diagram, with its inputs (the domain word, in application order) on one side and its outputs on the other.  Since no generator involves both ♭ and □, the □-strands form a planar forest of comultiplication trees, possibly ending in a counit, exactly as in Comonad; so as there, each □-input is assigned a number kᵢ of □-outputs, and these groups tile the □-outputs in order.  This sequence of kᵢ, over the □-inputs only, is the invariant of a cell (its "signature").  Every equation preserves it, and conversely two parallel cells with the same signature are equal.  To see the latter, note that the trees of the surviving □-inputs (those with kᵢ ≥ 1) cut the diagram into regions: one between each two consecutive trees (and one before the first and after the last), containing some inputs and outputs, and one between each two consecutive outputs of a single tree, containing none.  The ♭-strands, which cannot cross □-strands, stay in their regions.  The □-inputs with kᵢ = 0 end in counits, which by interchange can be done first, so each region holds a pure ♭-cell ♭ᵐ ⇒ ♭ⁿ, which is unique since Coreflector is locally posetal.  Thus a cell is determined by its signature.

   That pure ♭-cell exists exactly when m ≥ 1 or n = 0, so a signature is realized when no region with ♭-outputs lacks ♭-inputs.  We enumerate the realizable ones by consuming the domain one input at a time, from the first-applied end: a □-input takes some number k of the leading □-outputs, and a ♭-input takes all the leading ♭-outputs (possibly none), since in every realization those lie in its region, and giving them all to the first ♭-input of the region leaves the others with none.  This produces each cell exactly once.

   In particular, the theory is not locally posetal, since its comonad part isn't.  It has no discrete variant: we could make ♭ discrete as in Coreflector, but there has been no need. *)

module TestmodeGen = struct
  let name = Util.Rollback.ref "Type"

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module FlatGen (Testmode : Mode.Generated with module G := TestmodeGen) = struct
  type src = Testmode.t
  type tgt = Testmode.t

  let src = Testmode.mode
  let tgt = Testmode.mode
  let name = Util.Rollback.ref "♭"

  (* ♭ is a coreflector, hence a right adjoint. *)
  let transparency = `Singleton

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module BoxGen (Testmode : Mode.Generated with module G := TestmodeGen) = struct
  type src = Testmode.t
  type tgt = Testmode.t

  let src = Testmode.mode
  let tgt = Testmode.mode
  let name = Util.Rollback.ref "□"

  (* As in Comonad, □ is treated as a right adjoint. *)
  let transparency = `Singleton

  type nonparametric = D.zero

  let nonparametric = D.zero
end

module Cells
    (Testmode : Mode.Generated with module G := TestmodeGen)
    (Flat : Modality.Generated with module G := FlatGen(Testmode))
    (Box : Modality.Generated with module G := BoxGen(Testmode)) =
struct
  let typ = Testmode.mode
  let flat = Modality.of_gen Flat.modality
  let box = Modality.of_gen Box.modality
  let flat_counit_gen = Modalcell.generate "ε♭" flat (Modality.id typ)

  let flat_comult_gen =
    Modalcell.generate "Δ♭" flat (Path (Suc (Suc (Zero, Flat.modality), Flat.modality), typ))

  let box_counit_gen = Modalcell.generate "ε□" box (Modality.id typ)

  let box_comult_gen =
    Modalcell.generate "δ□" box (Path (Suc (Suc (Zero, Box.modality), Box.modality), typ))

  let flat_counit = Modalcell.of_gen flat_counit_gen
  let flat_comult = Modalcell.of_gen flat_comult_gen
  let box_counit = Modalcell.of_gen box_counit_gen
  let box_comult = Modalcell.of_gen box_comult_gen

  let sinister : type a f b. (a, f, b) Modality.t -> (a, f, b) Modalcell.sinister option = function
    | Path (Zero, mode) -> Some (Modalcell.id_sinister mode)
    | _ -> None

  (* The number of □s in a modality. *)
  let rec boxes : type a m b. (a, m, b) Modality.t -> int = function
    | Path (Zero, _) -> 0
    | Path (Suc (inner, g), mode) -> (
        let rest = boxes (Path (inner, mode)) in
        match Modality.Gen.compare g Box.modality with
        | Eq -> rest + 1
        | Neq -> rest)

  (* The signature of a 2-cell: for each □ in its domain, in application order, the number of □s in its codomain that it is sent to.  The ♭s don't appear. *)
  let rec signature : type a m n b. (a, m, n, b) Modalcell.t -> int list = function
    | Modalcell.Id m -> List.init (boxes m) (fun _ -> 1)
    | Modalcell.Gen g -> (
        match
          ( Modalcell.Gen.compare g box_counit_gen,
            Modalcell.Gen.compare g box_comult_gen,
            Modalcell.Gen.compare g flat_counit_gen,
            Modalcell.Gen.compare g flat_comult_gen )
        with
        | Eq, _, _, _ -> [ 0 ]
        | _, Eq, _, _ -> [ 2 ]
        | _, _, Eq, _ | _, _, _, Eq -> []
        | Neq, Neq, Neq, Neq -> failwith "comonad with coreflector: unrecognized generating 2-cell")
    | Modalcell.Hcomp (_, _, y, x) -> signature x @ signature y
    | Modalcell.Vcomp (y, x) ->
        (* Partition y's sequence into groups whose sizes are given by x's sequence, and sum each group, to get the composite's sequence. *)
        let rec partition xs ys =
          match xs with
          | [] -> []
          | k :: xs' ->
              let grp = List.filteri (fun i _ -> i < k) ys in
              let rest = List.filteri (fun i _ -> i >= k) ys in
              List.fold_left ( + ) 0 grp :: partition xs' rest in
        partition (signature x) (signature y)

  (* Two parallel 2-cells are equal exactly when they have the same signature. *)
  let compare : type a m n b. (a, m, n, b) Modalcell.t -> (a, m, n, b) Modalcell.t -> bool =
   fun c1 c2 -> signature c1 = signature c2

  (* The canonical cell from a generator g of a comonad to a power of it, given its counit and comultiplication: the counit for the zeroth power, and otherwise a chain of comultiplications (the leading output is left alone and the rest is split further; coassociativity means any other association would give an equal cell).  Returns None if the target isn't a power of g. *)
  let rec chain : type g n.
      (Testmode.t, g, Testmode.t) Modality.gen ->
      (Testmode.t, (Testmode.t Modality.id, g) Modality.suc, Testmode.t Modality.id, Testmode.t)
      Modalcell.t ->
      ( Testmode.t,
        (Testmode.t Modality.id, g) Modality.suc,
        ((Testmode.t Modality.id, g) Modality.suc, g) Modality.suc,
        Testmode.t )
      Modalcell.t ->
      (Testmode.t, n, Testmode.t) Modality.t ->
      (Testmode.t, (Testmode.t Modality.id, g) Modality.suc, n, Testmode.t) Modalcell.t option =
   fun g counit comult n ->
    match n with
    | Path (Zero, _) -> Some counit
    | Path (Suc (Zero, h), _) -> (
        match Modality.Gen.compare h g with
        | Eq -> Some (Modalcell.id (Modality.of_gen g))
        | Neq -> None)
    | Path (Suc (inner, h), mode) -> (
        match Modality.Gen.compare h g with
        | Eq -> (
            match chain g counit comult (Path (inner, mode)) with
            | Some rest ->
                let step =
                  Modalcell.hcomp (Suc (Zero, h)) (Suc (Zero, h)) rest
                    (Modalcell.id (Modality.of_gen g)) in
                Some (Modalcell.vcomp step comult)
            | None -> None)
        | Neq -> None)

  (* All the cells x ⇒ y, one for each realizable signature, as described above.  We produce them lazily so that find_unique can stop after two. *)
  let rec cells : type a m n b.
      (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) Modalcell.t Seq.t =
   fun x y ->
    match x with
    | Path (Zero, _) -> (
        match y with
        | Path (Zero, _) -> Seq.return (Modalcell.id x)
        | Path (Suc _, _) -> Seq.empty)
    | Path (Suc (inner, g), xb) -> (
        let x' = Modality.Path (inner, xb) in
        let splits = List.to_seq (Modality.splits y) in
        match (Modality.Gen.compare g Box.modality, Modality.Gen.compare g Flat.modality) with
        | Eq, _ ->
            (* A □ is sent to any number of leading □s, by the cell cg, and the rest of x to the rest of y. *)
            Seq.concat_map
              (fun (Modality.Split (p, r, ev)) ->
                match Mode.compare (Modality.tgt p) typ with
                | Neq -> Seq.empty
                | Eq -> (
                    match chain Box.modality box_counit box_comult p with
                    | Some cg ->
                        Seq.map (fun cr -> Modalcell.hcomp (Suc (Zero, g)) ev cr cg) (cells x' r)
                    | None -> Seq.empty))
              splits
        | _, Eq -> (
            (* A ♭ is sent to all the leading ♭s, which form the longest prefix that is a power of ♭. *)
            let longest =
              Seq.fold_left
                (fun acc (Modality.Split (p, r, ev)) ->
                  match Mode.compare (Modality.tgt p) typ with
                  | Neq -> acc
                  | Eq -> (
                      match chain Flat.modality flat_counit flat_comult p with
                      | Some cg ->
                          Some
                            (fun () ->
                              Seq.map
                                (fun cr -> Modalcell.hcomp (Suc (Zero, g)) ev cr cg)
                                (cells x' r))
                      | None -> acc))
                None splits in
            match longest with
            | Some f -> f ()
            | None -> Seq.empty)
        | Neq, Neq -> failwith "comonad with coreflector: unrecognized generator")

  let find_unique : type a m n b.
      (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) Modalcell.t option =
   fun x y ->
    match Seq.take 2 (cells x y) () with
    | Cons (c, rest) -> (
        match rest () with
        | Nil -> Some c
        | Cons _ -> None)
    | Nil -> None

  let find_all : type a m n b.
      (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) Modalcell.t list option =
   fun x y -> Some (List.of_seq (cells x y))

  let parametric_locker : type a. a Mode.t -> (a Modalcell.parametric_locker, string) Result.t =
   fun _ -> Error "comonad with coreflector"

  (* Since parallel 2-cells can differ, we display a cell by its signature. *)
  let to_string : type a m n b. (a, m, n, b) Modalcell.t -> string =
   fun c -> "[" ^ String.concat "," (List.map string_of_int (signature c)) ^ "]"
end

let install modes modalities modalcells =
  (match modes with
  | [ ty ] -> TestmodeGen.name := ty
  | [] -> ()
  | _ -> failwith "wrong number of mode names for comonad with coreflector mode theory");
  let module Testmode = Mode.Generate (TestmodeGen) in
  let module Flat = FlatGen (Testmode) in
  let module Box = BoxGen (Testmode) in
  (match modalities with
  | [ flat; box ] ->
      Flat.name := flat;
      Box.name := box
  | [] -> ()
  | _ -> failwith "wrong number of modality names for comonad with coreflector mode theory");
  Modality.set_one_char true modalities;
  let module Flat = Modality.Generate (Flat) in
  let module Box = Modality.Generate (Box) in
  let module Cells = Cells (Testmode) (Flat) (Box) in
  (* Only the cells of the comonad □ can be renamed, since those of the coreflector ♭ are determined by their domain and codomain. *)
  (match modalcells with
  | [] -> ()
  | [ eps; delta ] ->
      Modalcell.rename Cells.box_counit eps;
      Modalcell.rename Cells.box_comult delta
  | _ -> failwith "wrong number of modal cell names for comonad with coreflector mode theory");
  Modalcell.choose_theory (module Cells : Modalcell.Theory)
