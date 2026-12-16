{` CBPV from modalities and a cost object, implemented with more general modal datatypes and record types. `}

option modal ≔ left factored coreflection (modes ≔ DType CType Disc, modalities ≔ □ △ ϕ)

{` HOTT function extensionality `}

def funext (A B : Disc) (f g : A → B) (H : (x : A) → Id B (f x) (g x))
  : Id (A → B) f g
  ≔ x ⤇ calc
  f x.0
  = f x.1
      by ap f x.2
  = g x.1
      by H x.1 ∎

{` Modal operator `}

def ϕ (A :ϕ| DType) : CType ≔ data [ ϕ. (_ :ϕ| A) ]

{` Cost object `}

axiom ℂ : DType

{` Linear hom-space `}

def lollipop (A B :□ϕ| DType) : Disc ≔ sig (
  (x :ϕ△| _) .unlol : (_ :ϕ| A) → ϕ B )

notation(0) A "⊸" B ≔ lollipop A B

{` Free and forgetful functors `}

def F (X :△| Disc) : DType ≔ data [ free. (_ : ℂ) (_ :△| X) ]

def U (A :□ϕ| DType) : Disc ≔ ℂ ⊸ A

{` Conjugation for the adjunction. `}

def conj (X : Disc) (A :□ϕ| DType) : (F X ⊸ A) → (X → U A) ≔ f x ↦ (
  unlol ≔ c ↦ (f :ϕ△| _) .unlol (free. c x))

def coconj (X : Disc) (A :□ϕ| DType) : (X → U A) → (F X ⊸ A) ≔ f ↦ (
  unlol ≔ y ↦ match (y :ϕ| _) [ free. c x ↦ (f x :ϕ△| _) .unlol c ])
                    
def conj_of_coconj (X : Disc) (A :□ϕ| DType) (f : F X ⊸ A)
  : Id (F X ⊸ A) (coconj X A (conj X A f)) f
  ≔ (
  unlol ≔ u ⤇ match (u.0 :ϕ| _) [ free. _ _ ↦ ap ((f :ϕ△| _) .unlol) u.2 ])

def coconj_of_conj (X : Disc) (A :□ϕ| DType) (f : X → U A)
  : Id (X → U A) (conj X A (coconj X A f)) f
  ≔ funext X (U A) (conj X A (coconj X A f)) f (x ↦ refl (f x))
