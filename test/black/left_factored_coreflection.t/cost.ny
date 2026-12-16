{` CBPV from modalities and a cost object. `}

option modal ≔ left factored coreflection (modes ≔ DType CType Disc, modalities ≔ □ △ ϕ)

{` Products of discrete types `}

def D.prod (A B : DType) : DType ≔ sig ( fst : A, snd : B )

notation(2) A "×" B ≔ D.prod A B

{` HOTT function extensionality `}

def funext (A B : Disc) (f g : A → B) (H : (x : A) → Id B (f x) (g x))
  : Id (A → B) f g
  ≔ x ⤇ calc
  f x.0
  = f x.1
      by ap f x.2
  = g x.1
      by H x.1 ∎

{` Modal operators `}

def ϕ (A :ϕ| DType) : CType ≔ data [ ϕ. (_ :ϕ| A) ]

def △ (X :△| Disc) : DType ≔ data [ △. (_ :△| X) ]

def □ (A :□| CType) : Disc ≔ sig ( (_ :ϕ△| _) .□ : A )

{` Cost object `}

axiom ℂ : DType

{` Linear hom-space `}

def lollipop (A B :□ϕ| DType) : Disc ≔ □ (ϕ A → ϕ B)

notation(0) A "⊸" B ≔ lollipop A B

{` Free and forgetful functors `}

def F (X :△| Disc) : DType ≔ ℂ × △ X

def U (A :□ϕ| DType) : Disc ≔ ℂ ⊸ A

{` Conjugation for the adjunction. `}

def conj (X : Disc) (A :□ϕ| DType) : (F X ⊸ A) → (X → U A) ≔ f x ↦
  let g :□| _ ≔ (f :ϕ△| _) .□ in
  (□ ≔ [ ϕ. c ↦ g (ϕ. (c, △. x)) ])

def coconj (X : Disc) (A :□ϕ| DType) : (X → U A) → (F X ⊸ A) ≔ f ↦ (
  □ ≔ [ ϕ. (c, △. x) ↦ (f x :ϕ△| _) .□ (ϕ. c) ])

def conj_of_coconj (X : Disc) (A :□ϕ| DType) (f : F X ⊸ A)
  : Id (F X ⊸ A) (coconj X A (conj X A f)) f
  ≔ (□ ≔ u ⤇ match u.0 [ ϕ. (_, △. _) ↦ ap ((f :ϕ△| _) .□) u.2 ])

def coconj_of_conj (X : Disc) (A :□ϕ| DType) (f : X → U A)
  : Id (X → U A) (conj X A (coconj X A f)) f
  ≔ funext X (U A) (conj X A (coconj X A f)) f
      (x ↦ (□ ≔ u ⤇ match u.0 [ ϕ. c0 ↦ ap ((f x :ϕ△| _) .□) u.2 ]))
