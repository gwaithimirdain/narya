open Dim

(* A mode theory for guarded recursion with two modes, Type and Timed, and five generating modalities:

     ▲ : Type → Timed
     ■ : Timed → Type
     ◆ : Timed → Type
     ▶ : Timed → Timed ("later")
     ◀ : Timed → Timed ("earlier")

   with adjunctions ◆ ⊣ ▲ ⊣ ■ and ◀ ⊣ ▶, and a cell 1 ⇒ ▶ whose mate is ◀ ⇒ 1.  As in Tconn, ◆▲ ≅ 1 and ■▲ ≅ 1; and in addition ◀▶ ≅ 1, ■▶ ≅ ■, ■◀ ≅ ■, ◀▲ ≅ ▲, ◆▶▶ ≅ ◆▶, ▶▲◆▶ ≅ ▲◆▶, and ◆▶▲■ ≅ ◆▶.  The theory is locally posetal (any two parallel 2-cells are equal).

   The intended semantics of Timed is the "topos of trees", consisting of diagrams ... → A₂ → A₁ → A₀ of objects of Type.  Here ■ takes the limit, ▲ makes a constant diagram, ◆ extracts A₀, ◀ shifts to (◀A)ₙ = Aₙ₊₁, and ▶ shifts the other way to (▶A)ₙ₊₁ = Aₙ with (▶A)₀ = 1.  Thus ◆◀ⁿ extracts Aₙ, while ◆▶ is constant at the terminal object 1.  This explains the last three isomorphisms: in each of them, both sides are constant at a terminal object.  The last one doesn't follow from the others: they yield a cell ◆▶▲■ ⇒ ◆▶, but none in the other direction.

   Every composite modality is isomorphic to exactly one of the following normal forms, where m,n ≥ 0:

     Type → Type:    1  and  ◆▶▲
     Type → Timed:   ▶ᵐ▲  and  ▲◆▶▲
     Timed → Type:   ■  and  ◆◀ⁿ  and  ◆▶
     Timed → Timed:  ▶ᵐ◀ⁿ  and  ▶ᵐ▲■  and  ▶ᵐ▲◆◀ⁿ  and  ▲◆▶

   To see that these are distinct, and which 2-cells there are between them, note that in the semantics each component (at some level i, if the target is Timed) of a functor out of Timed is either the limit of A, some Aₙ, or 1.  There is a unique natural transformation from each of these to each later one in the list lim A → ... → A₂ → A₁ → A₀ → 1, and none in the other direction.  So there is at most one cell between two normal forms, and it exists just when there is one at each level.  Explicitly, there are cells

     ■ ⇒ ... ⇒ ◆◀ⁿ ⇒ ... ⇒ ◆◀ ⇒ ◆ ⇒ ◆▶
     1 ⇒ ◆▶▲
     ▲ ⇒ ▶▲ ⇒ ... ⇒ ▶ᵐ▲ ⇒ ... ⇒ ▲◆▶▲

     ▶ᵐ◀ⁿ ⇒ ▶ᵏ◀ˡ       if m ≤ k and l ≤ n+(k-m)
     ▶ᵐ◀ⁿ ⇒ ▶ᵏ▲◆◀ˡ     if m ≤ k and l ≤ n+(k-m)
     ▶ᵐ▲■ ⇒ ▶ᵏ◀ˡ       if m ≤ k
     ▶ᵐ▲■ ⇒ ▶ᵏ▲■       if m ≤ k
     ▶ᵐ▲■ ⇒ ▶ᵏ▲◆◀ˡ     if m ≤ k
     ▶ᵐ▲◆◀ⁿ ⇒ ▶ᵏ▲◆◀ˡ   if m ≤ k and l ≤ n
     anything ⇒ ▲◆▶

   and no others.  All of these are constructed below out of the generating cells, so the generators and relations of the theory are complete for the semantics. *)

module TypeGen = struct
  let name = "Type"
  let nonparametric = D.Wrap D.zero
end

module TimedGen = struct
  let name = "Timed"
  let nonparametric = D.Wrap D.zero
end

module TriangleGen
    (Type : Mode.Generated with module G := TypeGen)
    (Timed : Mode.Generated with module G := TimedGen) =
struct
  type src = Type.t
  type tgt = Timed.t

  let src = Type.mode
  let tgt = Timed.mode
  let name = "▲"

  (* ▲ is the inverse image of a locally connected geometric morphism, hence preserves everything. *)
  let transparency = `Any
  let nonparametric = D.Wrap D.zero
end

module BoxGen
    (Type : Mode.Generated with module G := TypeGen)
    (Timed : Mode.Generated with module G := TimedGen) =
struct
  type src = Timed.t
  type tgt = Type.t

  let src = Timed.mode
  let tgt = Type.mode
  let name = "■"

  (* ■ is not a left adjoint. *)
  let transparency = `Singleton
  let nonparametric = D.Wrap D.zero
end

module DiamondGen
    (Type : Mode.Generated with module G := TypeGen)
    (Timed : Mode.Generated with module G := TimedGen) =
struct
  type src = Timed.t
  type tgt = Type.t

  let src = Timed.mode
  let tgt = Type.mode
  let name = "◆"

  (* ◆ is evaluation at 0.  Since nothing lies below 0, it preserves function-types as well as limits and colimits, hence everything. *)
  let transparency = `Any
  let nonparametric = D.Wrap D.zero
end

module LaterGen (Timed : Mode.Generated with module G := TimedGen) = struct
  type src = Timed.t
  type tgt = Timed.t

  let src = Timed.mode
  let tgt = Timed.mode
  let name = "▶"

  (* ▶ is not a left adjoint.  In particular, it doesn't preserve the empty type, since (▶∅)₀ = 1. *)
  let transparency = `Singleton
  let nonparametric = D.Wrap D.zero
end

module EarlierGen (Timed : Mode.Generated with module G := TimedGen) = struct
  type src = Timed.t
  type tgt = Timed.t

  let src = Timed.mode
  let tgt = Timed.mode
  let name = "◀"

  (* ◀ is a left adjoint.  Semantically, it is the inverse image of a geometric morphism, so it also preserves finitary inductive types, but for now we are conservative.  It doesn't preserve function-types, and hence not all inductive types: an element of (◀(A → B))ₙ = (A → B)ₙ₊₁ includes a function A₀ → B₀, which ◀A and ◀B know nothing about. *)
  let transparency = `Nonrecursive
  let nonparametric = D.Wrap D.zero
end

module StronglyGuardedCells
    (Type : Mode.Generated with module G := TypeGen)
    (Timed : Mode.Generated with module G := TimedGen)
    (Triangle : Modality.Generated with module G := TriangleGen(Type)(Timed))
    (Box : Modality.Generated with module G := BoxGen(Type)(Timed))
    (Diamond : Modality.Generated with module G := DiamondGen(Type)(Timed))
    (Later : Modality.Generated with module G := LaterGen(Timed))
    (Earlier : Modality.Generated with module G := EarlierGen(Timed)) =
struct
  let id_type = Modality.id Type.mode
  let id_timed = Modality.id Timed.mode

  (* The five generating modalities, first as generators and then as modalities. *)
  let gtri = Triangle.modality
  let gbox = Box.modality
  let gdia = Diamond.modality
  let glater = Later.modality
  let gearlier = Earlier.modality
  let tri = Modality.of_gen gtri
  let box = Modality.of_gen gbox
  let dia = Modality.of_gen gdia
  let later = Modality.of_gen glater
  let earlier = Modality.of_gen gearlier

  type ('m, 'g) suc = ('m, 'g) Modality.suc
  type 'a id = 'a Modality.id

  (* ********** Isomorphisms and whiskering ********** *)

  type ('a, 'm, 'n, 'b) iso = {
    fwd : ('a, 'm, 'n, 'b) Modalcell.t;
    bwd : ('a, 'n, 'm, 'b) Modalcell.t;
  }

  let iso_id m = { fwd = Modalcell.id m; bwd = Modalcell.id m }

  (* Composition in diagrammatic order. *)
  let ( >>> ) x y = Modalcell.vcomp y x
  let iso_comp x y = { fwd = x.fwd >>> y.fwd; bwd = y.bwd >>> x.bwd }

  (* Evidence for whiskering a cell between words of known length by an arbitrary modality on the target side: the suffix is the number of generators, which are given from target to source. *)

  let w1 : type a g b n c.
      (a, g, b) Modality.Gen.t -> (a, (b id, g) suc, b, n, c, (n, g) suc) Modality.comp =
   fun g -> Suc (Zero, g)

  let w2 : type a h b g c n d.
      (b, g, c) Modality.Gen.t ->
      (a, h, b) Modality.Gen.t ->
      (a, ((c id, g) suc, h) suc, c, n, d, ((n, g) suc, h) suc) Modality.comp =
   fun g h -> Suc (w1 g, h)

  let w3 : type a k b h c g d n e.
      (c, g, d) Modality.Gen.t ->
      (b, h, c) Modality.Gen.t ->
      (a, k, b) Modality.Gen.t ->
      (a, (((d id, g) suc, h) suc, k) suc, d, n, e, (((n, g) suc, h) suc, k) suc) Modality.comp =
   fun g h k -> Suc (w2 g h, k)

  let w4 : type a l b k c h d g e n f.
      (d, g, e) Modality.Gen.t ->
      (c, h, d) Modality.Gen.t ->
      (b, k, c) Modality.Gen.t ->
      (a, l, b) Modality.Gen.t ->
      ( a,
        ((((e id, g) suc, h) suc, k) suc, l) suc,
        e,
        n,
        f,
        ((((n, g) suc, h) suc, k) suc, l) suc )
      Modality.comp =
   fun g h k l -> Suc (w3 g h k, l)

  (* Whisker on the target side by an arbitrary modality. *)
  let post = Modalcell.postwhisker
  let iso_post ms ns m x = { fwd = post ms ns m x.fwd; bwd = post ns ms m x.bwd }

  (* Whisker on the source side by one generator. *)
  let pre : type a g b m n c.
      (b, m, n, c) Modalcell.t ->
      (a, g, b) Modality.Gen.t ->
      (a, (m, g) suc, (n, g) suc, c) Modalcell.t =
   fun x g -> Modalcell.prewhisker (w1 g) (w1 g) x (Modality.of_gen g)

  let iso_pre x g = { fwd = pre x.fwd g; bwd = pre x.bwd g }

  (* ********** Generating cells ********** *)

  let word2 g h = Modality.suc (Modality.of_gen g) h
  let word3 g h k = Modality.suc (word2 g h) k
  let word4 g h k l = Modality.suc (word3 g h k) l
  let gen name m n = Modalcell.of_gen (Modalcell.generate name m n)

  (* Each isomorphism consists of two generating cells.  Since the theory is posetal, any two parallel cells act identically, so it does not matter that these are freely generated rather than literally inverse, or that some of them could be derived from others. *)
  let gen_iso sm m sn n = { fwd = gen (sm ^ "⇨" ^ sn) m n; bwd = gen (sn ^ "⇨" ^ sm) n m }

  (* ▲ ⊣ ■ *)
  let tribox_id = gen "▲■⇨1" (word2 gtri gbox) id_timed
  let boxtri = gen_iso "■▲" (word2 gbox gtri) "1" id_type

  (* ◆ ⊣ ▲ *)
  let id_tridia = gen "1⇨▲◆" id_timed (word2 gtri gdia)
  let diatri = gen_iso "◆▲" (word2 gdia gtri) "1" id_type
  let box_dia = gen "■⇨◆" box dia

  (* ◀ ⊣ ▶ *)
  let id_laterearlier = gen "1⇨▶◀" id_timed (word2 glater gearlier)
  let earlierlater = gen_iso "◀▶" (word2 gearlier glater) "1" id_timed

  (* 1 ⇒ ▶ and its mate ◀ ⇒ ◀▶ ≅ 1 *)
  let next = gen "1⇨▶" id_timed later
  let previous = post Zero (w1 glater) earlier next >>> earlierlater.fwd

  (* The other isomorphisms *)
  let boxlater = gen_iso "■▶" (word2 gbox glater) "■" box
  let boxearlier = gen_iso "■◀" (word2 gbox gearlier) "■" box
  let earliertri = gen_iso "◀▲" (word2 gearlier gtri) "▲" tri
  let dialater = word2 gdia glater
  let dialaterlater = gen_iso "◆▶▶" (word3 gdia glater glater) "◆▶" dialater

  let latertridialater =
    gen_iso "▶▲◆▶" (word4 glater gtri gdia glater) "▲◆▶" (word3 gtri gdia glater)

  let dialatertribox = gen_iso "◆▶▲■" (word4 gdia glater gtri gbox) "◆▶" dialater

  (* ◆▶◀ ≅ ◆▶ is derivable: ◆▶◀ ⇒ ◆▶ is by previous, while ◆▶ ⇒ ◆▶▶◀ ≅ ◆▶◀. *)
  let dialaterearlier =
    {
      fwd = post (w1 gearlier) Zero dialater previous;
      bwd =
        post Zero (w2 glater gearlier) dialater id_laterearlier >>> pre dialaterlater.fwd gearlier;
    }

  (* ◆▶▲◆ ≅ ◆▶ is also derivable: ◆▶ ⇒ ◆▶▲◆ is by the unit, while ◆▶▲◆ ⇒ ◆▶▲◆▶ ≅ ◆▲◆▶ ≅ ◆▶. *)
  let dialatertridia =
    {
      fwd =
        post Zero (w1 glater) (word4 gdia glater gtri gdia) next
        >>> post (w4 glater gtri gdia glater) (w3 gtri gdia glater) dia latertridialater.fwd
        >>> pre (pre diatri.fwd gdia) glater;
      bwd = post Zero (w2 gtri gdia) dialater id_tridia;
    }

  (* ********** Sinister modalities ********** *)

  (* The left adjoints are the composites of ▲ (left adjoint to ■), ◆ (left adjoint to ▲), and ◀ (left adjoint to ▶). *)
  let sinister_gen : type a g b.
      (a, g, b) Modality.Gen.t -> (a, (b id, g) suc, b) Modalcell.sinister option =
   fun g ->
    match
      (Modality.Gen.compare g gtri, Modality.Gen.compare g gdia, Modality.Gen.compare g gearlier)
    with
    | Eq, _, _ ->
        Some
          (Sinister
             (Adjunction
                {
                  left = tri;
                  right = box;
                  right_left = w1 gtri;
                  unit = boxtri.bwd;
                  left_right = w1 gbox;
                  counit = tribox_id;
                }))
    | _, Eq, _ ->
        Some
          (Sinister
             (Adjunction
                {
                  left = dia;
                  right = tri;
                  right_left = w1 gdia;
                  unit = id_tridia;
                  left_right = w1 gtri;
                  counit = diatri.fwd;
                }))
    | _, _, Eq ->
        Some
          (Sinister
             (Adjunction
                {
                  left = earlier;
                  right = later;
                  right_left = w1 gearlier;
                  unit = id_laterearlier;
                  left_right = w1 glater;
                  counit = earlierlater.fwd;
                }))
    | _ -> None

  let rec sinister : type a f b. (a, f, b) Modality.t -> (a, f, b) Modalcell.sinister option =
    function
    | Path (Zero, mode) -> Some (Modalcell.id_sinister mode)
    | Path (Suc (Zero, g), _) -> sinister_gen g
    | Path (Suc (f, g), tgt) -> (
        match (sinister (Path (f, tgt)), sinister_gen g) with
        | Some (Sinister f), Some (Sinister g') -> Some (Modalcell.comp_adjunction (w1 g) f g')
        | _ -> None)

  (* Locally posetal: any two parallel 2-cells are equal. *)
  let compare : type a m n b. (a, m, n, b) Modalcell.t -> (a, m, n, b) Modalcell.t -> bool =
   fun _ _ -> true

  (* ********** Normal forms ********** *)

  (* We represent the normal forms by a GADT indexed by the corresponding words, so that the operations on them are correct by construction. *)

  (* ▶ᵐ *)
  type _ laters = No_laters : Timed.t id laters | Later : 'm laters -> ('m, Later.t) suc laters

  (* ('m, 'mn) earliers says that 'mn = 'm◀ⁿ for some n. *)
  type (_, _) earliers =
    | No_earliers : ('m, 'm) earliers
    | Earlier : ('m, 'mn) earliers -> ('m, ('mn, Earlier.t) suc) earliers

  (* What can appear to the left of ■ or ◆◀ⁿ: 1 or ▶ᵐ▲. *)
  type (_, _) prefix =
    | Id : (Type.t id, Type.t) prefix
    | Tri : 'm laters -> (('m, Triangle.t) suc, Timed.t) prefix

  (* What can appear to the left of ◆▶: 1 or ▲. *)
  type (_, _) short =
    | Short_id : (Type.t id, Type.t) short
    | Short_tri : ((Timed.t id, Triangle.t) suc, Timed.t) short

  (* The normal forms with source Type. *)
  type (_, _) from_type =
    | Prefix : ('m, 'b) prefix -> ('m, 'b) from_type
    | Terminal_tri :
        ('m, 'b) short
        -> (((('m, Diamond.t) suc, Later.t) suc, Triangle.t) suc, 'b) from_type

  (* The normal forms with source Timed. *)
  type (_, _) from_timed =
    | Shift : 'm laters * ('m, 'mn) earliers -> ('mn, Timed.t) from_timed
    | Limit : ('m, 'b) prefix -> (('m, Box.t) suc, 'b) from_timed
    | Stage : ('m, 'b) prefix * (('m, Diamond.t) suc, 'mn) earliers -> ('mn, 'b) from_timed
    | Terminal : ('m, 'b) short -> ((('m, Diamond.t) suc, Later.t) suc, 'b) from_timed

  type (_, _, _) nf =
    | From_type : ('m, 'b) from_type -> (Type.t, 'm, 'b) nf
    | From_timed : ('m, 'b) from_timed -> (Timed.t, 'm, 'b) nf

  let rec of_laters : type m. m laters -> (Timed.t, m, Timed.t) Modality.t = function
    | No_laters -> id_timed
    | Later m -> Modality.suc (of_laters m) glater

  let rec of_earliers : type m mn b.
      (Timed.t, m, b) Modality.t -> (m, mn) earliers -> (Timed.t, mn, b) Modality.t =
   fun m -> function
    | No_earliers -> m
    | Earlier n -> Modality.suc (of_earliers m n) gearlier

  let of_prefix : type m b. (m, b) prefix -> (Type.t, m, b) Modality.t = function
    | Id -> id_type
    | Tri m -> Modality.suc (of_laters m) gtri

  let of_short : type m b. (m, b) short -> (Type.t, m, b) Modality.t = function
    | Short_id -> id_type
    | Short_tri -> tri

  let of_terminal : type m b.
      (m, b) short -> (Timed.t, ((m, Diamond.t) suc, Later.t) suc, b) Modality.t =
   fun q -> Modality.suc (Modality.suc (of_short q) gdia) glater

  let of_nf : type a m b. (a, m, b) nf -> (a, m, b) Modality.t = function
    | From_type (Prefix p) -> of_prefix p
    | From_type (Terminal_tri t) -> Modality.suc (of_terminal t) gtri
    | From_timed (Shift (m, n)) -> of_earliers (of_laters m) n
    | From_timed (Limit p) -> Modality.suc (of_prefix p) gbox
    | From_timed (Stage (p, n)) -> of_earliers (Modality.suc (of_prefix p) gdia) n
    | From_timed (Terminal t) -> of_terminal t

  (* ********** Normalization ********** *)

  (* An isomorphism from a given modality to some normal form. *)
  type (_, _, _) normalize =
    | Normalize : ('a, 'n, 'b) nf * ('a, 'm, 'n, 'b) iso -> ('a, 'm, 'b) normalize

  (* m◀ⁿ▲ ≅ m▲ *)
  let rec absorb_earliers : type m mn b.
      (Timed.t, m, b) Modality.t ->
      (m, mn) earliers ->
      (Type.t, (mn, Triangle.t) suc, (m, Triangle.t) suc, b) iso =
   fun m -> function
    | No_earliers -> iso_id (Modality.suc m gtri)
    | Earlier n ->
        iso_comp
          (iso_post (w2 gearlier gtri) (w1 gtri) (of_earliers m n) earliertri)
          (absorb_earliers m n)

  (* ▶ᵐ▲◆▶ ≅ ▲◆▶ *)
  let rec absorb_laters : type m.
      m laters ->
      ( Timed.t,
        (((m, Triangle.t) suc, Diamond.t) suc, Later.t) suc,
        (((Timed.t id, Triangle.t) suc, Diamond.t) suc, Later.t) suc,
        Timed.t )
      iso = function
    | No_laters -> iso_id (word3 gtri gdia glater)
    | Later m ->
        iso_comp
          (iso_post (w4 glater gtri gdia glater) (w3 gtri gdia glater) (of_laters m)
             latertridialater)
          (absorb_laters m)

  (* p◆▶ is always isomorphic to a terminal normal form. *)
  type (_, _) terminate =
    | Terminate :
        ('q, 'b) short
        * (Timed.t, (('m, Diamond.t) suc, Later.t) suc, (('q, Diamond.t) suc, Later.t) suc, 'b) iso
        -> ('m, 'b) terminate

  let terminate : type m b. (m, b) prefix -> (m, b) terminate = function
    | Id -> Terminate (Short_id, iso_id dialater)
    | Tri m -> Terminate (Short_tri, absorb_laters m)

  (* Add a generator on the source side of a normal form (i.e. applied first), and renormalize. *)

  let suc_tri : type m b. (m, b) from_timed -> (Type.t, (m, Triangle.t) suc, b) normalize = function
    | Shift (m, n) -> Normalize (From_type (Prefix (Tri m)), absorb_earliers (of_laters m) n)
    | Limit p -> Normalize (From_type (Prefix p), iso_post (w2 gbox gtri) Zero (of_prefix p) boxtri)
    | Stage (p, n) ->
        Normalize
          ( From_type (Prefix p),
            iso_comp
              (absorb_earliers (Modality.suc (of_prefix p) gdia) n)
              (iso_post (w2 gdia gtri) Zero (of_prefix p) diatri) )
    | Terminal q ->
        Normalize (From_type (Terminal_tri q), iso_id (Modality.suc (of_terminal q) gtri))

  let suc_box : type m b. (m, b) from_type -> (Timed.t, (m, Box.t) suc, b) normalize = function
    | Prefix p -> Normalize (From_timed (Limit p), iso_id (Modality.suc (of_prefix p) gbox))
    | Terminal_tri q ->
        Normalize
          ( From_timed (Terminal q),
            iso_post (w4 gdia glater gtri gbox) (w2 gdia glater) (of_short q) dialatertribox )

  let suc_dia : type m b. (m, b) from_type -> (Timed.t, (m, Diamond.t) suc, b) normalize = function
    | Prefix p ->
        Normalize (From_timed (Stage (p, No_earliers)), iso_id (Modality.suc (of_prefix p) gdia))
    | Terminal_tri q ->
        Normalize
          ( From_timed (Terminal q),
            iso_post (w4 gdia glater gtri gdia) (w2 gdia glater) (of_short q) dialatertridia )

  let suc_later : type m b. (m, b) from_timed -> (Timed.t, (m, Later.t) suc, b) normalize = function
    | Shift (m, No_earliers) ->
        Normalize (From_timed (Shift (Later m, No_earliers)), iso_id (of_laters (Later m)))
    | Shift (m, Earlier n) ->
        Normalize
          ( From_timed (Shift (m, n)),
            iso_post (w2 gearlier glater) Zero (of_earliers (of_laters m) n) earlierlater )
    | Limit p ->
        Normalize (From_timed (Limit p), iso_post (w2 gbox glater) (w1 gbox) (of_prefix p) boxlater)
    | Stage (p, No_earliers) ->
        let (Terminate (q, i)) = terminate p in
        Normalize (From_timed (Terminal q), i)
    | Stage (p, Earlier n) ->
        Normalize
          ( From_timed (Stage (p, n)),
            iso_post (w2 gearlier glater) Zero
              (of_earliers (Modality.suc (of_prefix p) gdia) n)
              earlierlater )
    | Terminal q ->
        Normalize
          ( From_timed (Terminal q),
            iso_post (w3 gdia glater glater) (w2 gdia glater) (of_short q) dialaterlater )

  let suc_earlier : type m b. (m, b) from_timed -> (Timed.t, (m, Earlier.t) suc, b) normalize =
    function
    | Shift (m, n) ->
        let nf = From_timed (Shift (m, Earlier n)) in
        Normalize (nf, iso_id (of_nf nf))
    | Limit p ->
        Normalize
          (From_timed (Limit p), iso_post (w2 gbox gearlier) (w1 gbox) (of_prefix p) boxearlier)
    | Stage (p, n) ->
        let nf = From_timed (Stage (p, Earlier n)) in
        Normalize (nf, iso_id (of_nf nf))
    | Terminal q ->
        Normalize
          ( From_timed (Terminal q),
            iso_post (w3 gdia glater gearlier) (w2 gdia glater) (of_short q) dialaterearlier )

  let suc_nf : type a g b n c.
      (b, n, c) nf -> (a, g, b) Modality.Gen.t -> (a, (n, g) suc, c) normalize =
   fun nf g ->
    match
      ( nf,
        Modality.Gen.compare g gtri,
        Modality.Gen.compare g gbox,
        Modality.Gen.compare g gdia,
        Modality.Gen.compare g glater,
        Modality.Gen.compare g gearlier )
    with
    | From_timed n, Eq, _, _, _, _ -> suc_tri n
    | From_type n, _, Eq, _, _, _ -> suc_box n
    | From_type n, _, _, Eq, _, _ -> suc_dia n
    | From_timed n, _, _, _, Eq, _ -> suc_later n
    | From_timed n, _, _, _, _, Eq -> suc_earlier n
    | _ -> failwith "strongly guarded: ill-typed or unrecognized modality composite in normalize"

  let rec normalize : type a m b. (a, m, b) Modality.t -> (a, m, b) normalize = function
    | Path (Zero, mode) -> (
        match (Mode.compare mode Type.mode, Mode.compare mode Timed.mode) with
        | Eq, _ -> Normalize (From_type (Prefix Id), iso_id id_type)
        | _, Eq -> Normalize (From_timed (Shift (No_laters, No_earliers)), iso_id id_timed)
        | _ -> failwith "strongly guarded: unrecognized mode in normalize")
    | Path (Suc (m, g), tgt) ->
        let (Normalize (n, i)) = normalize (Path (m, tgt)) in
        let (Normalize (ng, j)) = suc_nf n g in
        Normalize (ng, iso_comp (iso_pre i g) j)

  (* ********** 2-cells between normal forms ********** *)

  let ( let* ) = Option.bind

  (* ▶ᵐ ⇒ ▶ᵏ, if m ≤ k *)
  let rec laters_cell : type m k.
      m laters -> k laters -> (Timed.t, m, k, Timed.t) Modalcell.t option =
   fun m k ->
    match (m, k) with
    | No_laters, No_laters -> Some (Modalcell.id id_timed)
    | Later m, Later k ->
        let* c = laters_cell m k in
        Some (pre c glater)
    | No_laters, Later k ->
        let* c = laters_cell No_laters k in
        Some (c >>> post Zero (w1 glater) (of_laters k) next)
    | Later _, No_laters -> None

  (* p ⇒ q *)
  let prefix_cell : type m k b.
      (m, b) prefix -> (k, b) prefix -> (Type.t, m, k, b) Modalcell.t option =
   fun p q ->
    match (p, q) with
    | Id, Id -> Some (Modalcell.id id_type)
    | Tri m, Tri k ->
        let* c = laters_cell m k in
        Some (pre c gtri)
    | _ -> None

  let short_cell : type m k b. (m, b) short -> (k, b) short -> (Type.t, m, k, b) Modalcell.t option
      =
   fun p q ->
    match (p, q) with
    | Short_id, Short_id -> Some (Modalcell.id id_type)
    | Short_tri, Short_tri -> Some (Modalcell.id tri)
    | _ -> None

  (* m◀ⁿ ⇒ m *)
  let rec drop_earliers : type m mn b.
      (Timed.t, m, b) Modality.t -> (m, mn) earliers -> (Timed.t, mn, m, b) Modalcell.t =
   fun m -> function
    | No_earliers -> Modalcell.id m
    | Earlier n -> post (w1 gearlier) Zero (of_earliers m n) previous >>> drop_earliers m n

  (* m◀ⁿ ⇒ m◀ˡ, if l ≤ n *)
  let rec earliers_cell : type m mn ml b.
      (Timed.t, m, b) Modality.t ->
      (m, mn) earliers ->
      (m, ml) earliers ->
      (Timed.t, mn, ml, b) Modalcell.t option =
   fun m n l ->
    match (n, l) with
    | _, No_earliers -> Some (drop_earliers m n)
    | Earlier n, Earlier l ->
        let* c = earliers_cell m n l in
        Some (pre c gearlier)
    | No_earliers, Earlier _ -> None

  (* Whisker a cell m ⇒ k on the source side by ◀ⁿ. *)
  type (_, _, _) pre_earliers =
    | Pre_earliers :
        ('k, 'kn) earliers * (Timed.t, 'mn, 'kn, 'b) Modalcell.t
        -> ('mn, 'k, 'b) pre_earliers

  let rec pre_earliers : type m k mn b.
      (Timed.t, m, k, b) Modalcell.t -> (m, mn) earliers -> (mn, k, b) pre_earliers =
   fun c -> function
    | No_earliers -> Pre_earliers (No_earliers, c)
    | Earlier n ->
        let (Pre_earliers (kn, c)) = pre_earliers c n in
        Pre_earliers (Earlier kn, pre c gearlier)

  let rec earliers_comp : type m mn mnl. (m, mn) earliers -> (mn, mnl) earliers -> (m, mnl) earliers
      =
   fun n -> function
    | No_earliers -> n
    | Earlier l -> Earlier (earliers_comp n l)

  (* ▶ᵐ ⇒ ▶ᵏ◀ᵏ⁻ᵐ, if m ≤ k *)
  let rec raise_laters : type m k. m laters -> k laters -> (m, k, Timed.t) pre_earliers option =
   fun m k ->
    match Modality.compare (of_laters m) (of_laters k) with
    | Eq -> Some (Pre_earliers (No_earliers, Modalcell.id (of_laters m)))
    | Neq -> (
        match k with
        | No_laters -> None
        | Later k ->
            let* (Pre_earliers (n, c)) = raise_laters m k in
            let unit = post Zero (w2 glater gearlier) (of_laters k) id_laterearlier in
            let (Pre_earliers (n, d)) = pre_earliers unit n in
            Some (Pre_earliers (earliers_comp (Earlier No_earliers) n, c >>> d)))

  (* Given p■ ⇒ m, we have p■ ≅ p■◀ⁿ ⇒ m◀ⁿ. *)
  let rec limit_earliers : type p m mn b.
      (Type.t, p, b) Modality.t ->
      (Timed.t, (p, Box.t) suc, m, b) Modalcell.t ->
      (m, mn) earliers ->
      (Timed.t, (p, Box.t) suc, mn, b) Modalcell.t =
   fun p c -> function
    | No_earliers -> c
    | Earlier n ->
        post (w1 gbox) (w2 gbox gearlier) p boxearlier.bwd >>> pre (limit_earliers p c n) gearlier

  (* p◆ ⇒ p◆▶ ≅ q◆▶.  Since there is only one possible q with each target, this always exists. *)
  let stage_terminal : type p q b.
      (p, b) prefix ->
      (q, b) short ->
      (Timed.t, (p, Diamond.t) suc, ((q, Diamond.t) suc, Later.t) suc, b) Modalcell.t option =
   fun p q ->
    let next = post Zero (w1 glater) (Modality.suc (of_prefix p) gdia) next in
    match (terminate p, q) with
    | Terminate (Short_id, i), Short_id -> Some (next >>> i.fwd)
    | Terminate (Short_tri, i), Short_tri -> Some (next >>> i.fwd)
    | _ -> None

  let limit_stage : type p b.
      (p, b) prefix -> (Timed.t, (p, Box.t) suc, (p, Diamond.t) suc, b) Modalcell.t =
   fun p -> post (w1 gbox) (w1 gdia) (of_prefix p) box_dia

  let from_type_cell : type m n b.
      (m, b) from_type -> (n, b) from_type -> (Type.t, m, n, b) Modalcell.t option =
   fun m n ->
    match (m, n) with
    | Prefix p, Prefix q -> prefix_cell p q
    | Prefix p, Terminal_tri q ->
        let* c = stage_terminal p q in
        Some (post Zero (w2 gdia gtri) (of_prefix p) diatri.bwd >>> pre c gtri)
    | Terminal_tri p, Terminal_tri q ->
        let* c = short_cell p q in
        Some (pre (pre (pre c gdia) glater) gtri)
    | Terminal_tri _, Prefix _ -> None

  let from_timed_cell : type m n b.
      (m, b) from_timed -> (n, b) from_timed -> (Timed.t, m, n, b) Modalcell.t option =
   fun m n ->
    match (m, n) with
    (* From ▶ᵐ◀ⁿ *)
    | Shift (m, n), Shift (k, l) ->
        let* (Pre_earliers (n', c)) = raise_laters m k in
        let (Pre_earliers (n, c)) = pre_earliers c n in
        let* d = earliers_cell (of_laters k) (earliers_comp n' n) l in
        Some (c >>> d)
    | Shift (m, n), Stage (Tri k, l) ->
        let* (Pre_earliers (n', c)) = raise_laters m k in
        let (Pre_earliers (n, c)) = pre_earliers c n in
        let unit = post Zero (w2 gtri gdia) (of_laters k) id_tridia in
        let (Pre_earliers (n, d)) = pre_earliers unit (earliers_comp n' n) in
        let* e = earliers_cell (Modality.suc (of_prefix (Tri k)) gdia) n l in
        Some (c >>> d >>> e)
    | Shift (m, n), Terminal q ->
        let unit = post Zero (w2 gtri gdia) (of_laters m) id_tridia in
        let* c = stage_terminal (Tri m) q in
        Some (drop_earliers (of_laters m) n >>> unit >>> c)
    | Shift _, Limit _ -> None
    (* From p■ *)
    | Limit p, Limit q ->
        let* c = prefix_cell p q in
        Some (pre c gbox)
    | Limit p, Stage (q, l) ->
        let* c = prefix_cell p q in
        Some (pre c gbox >>> limit_earliers (of_prefix q) (limit_stage q) l)
    | Limit (Tri m), Shift (k, l) ->
        let* c = laters_cell m k in
        let counit = post (w2 gtri gbox) Zero (of_laters k) tribox_id in
        Some (pre (pre c gtri) gbox >>> limit_earliers (of_prefix (Tri k)) counit l)
    | Limit p, Terminal q ->
        let* c = stage_terminal p q in
        Some (limit_stage p >>> c)
    (* From p◆◀ⁿ *)
    | Stage (p, n), Stage (q, l) ->
        let* c = prefix_cell p q in
        let (Pre_earliers (n, c)) = pre_earliers (pre c gdia) n in
        let* d = earliers_cell (Modality.suc (of_prefix q) gdia) n l in
        Some (c >>> d)
    | Stage (p, n), Terminal q ->
        let* c = stage_terminal p q in
        Some (drop_earliers (Modality.suc (of_prefix p) gdia) n >>> c)
    | Stage _, (Shift _ | Limit _) -> None
    (* From q◆▶ *)
    | Terminal p, Terminal q ->
        let* c = short_cell p q in
        Some (pre (pre c gdia) glater)
    | Terminal _, (Shift _ | Limit _ | Stage _) -> None
    (* These are ill-typed, but OCaml doesn't know that Type.t and Timed.t are different. *)
    | Shift _, Stage (Id, _) | Limit Id, Shift _ -> None

  let nf_cell : type a m n b. (a, m, b) nf -> (a, n, b) nf -> (a, m, n, b) Modalcell.t option =
   fun m n ->
    match (m, n) with
    | From_type m, From_type n -> from_type_cell m n
    | From_timed m, From_timed n -> from_timed_cell m n
    | _ -> None

  (* To find a cell, we normalize both modalities, find one between the normal forms, and compose it with the isomorphisms. *)
  let find_unique : type a m n b.
      (a, m, b) Modality.t -> (a, n, b) Modality.t -> (a, m, n, b) Modalcell.t option =
   fun x y ->
    match Modality.compare x y with
    | Eq -> Some (Modalcell.id x)
    | Neq ->
        let (Normalize (m, i)) = normalize x in
        let (Normalize (n, j)) = normalize y in
        let* c = nf_cell m n in
        Some (i.fwd >>> c >>> j.bwd)

  (* Since the theory is locally posetal and find_unique decides whether there is a cell, it finds all of them. *)
  let find_all m n = Some (Option.to_list (find_unique m n))

  let parametric_locker : type a. a Mode.t -> (a Modalcell.parametric_locker, string) Result.t =
   fun _ -> Error "strongly guarded"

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
      let (Normalize (n, _)) = normalize m in
      Modality.Wrap (of_nf n)
  end
end

let install () =
  let module Type = Mode.Generate (TypeGen) in
  let module Timed = Mode.Generate (TimedGen) in
  let module Triangle = TriangleGen (Type) (Timed) in
  let module Box = BoxGen (Type) (Timed) in
  let module Diamond = DiamondGen (Type) (Timed) in
  let module Later = LaterGen (Timed) in
  let module Earlier = EarlierGen (Timed) in
  let module Triangle = Modality.Generate (Triangle) in
  let module Box = Modality.Generate (Box) in
  let module Diamond = Modality.Generate (Diamond) in
  let module Later = Modality.Generate (Later) in
  let module Earlier = Modality.Generate (Earlier) in
  let module Cells =
    StronglyGuardedCells (Type) (Timed) (Triangle) (Box) (Diamond) (Later) (Earlier)
  in
  Modalcell.choose_theory (module Cells : Modalcell.Theory);
  Modality.choose_theory (module Cells.Modalities : Modality.Theory);
  Gennames.set_slots
    {
      mode_slots = [ Mode.slot Type.mode; Mode.slot Timed.mode ];
      modality_slots =
        [
          Modality.gen_slot Triangle.modality;
          Modality.gen_slot Box.modality;
          Modality.gen_slot Diamond.modality;
          Modality.gen_slot Later.modality;
          Modality.gen_slot Earlier.modality;
        ];
      cell_slots = [];
    }
