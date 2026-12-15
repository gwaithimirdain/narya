{` CBPV from modalities and a cost object. `}

option modal ≔ left factored coreflection (modes ≔ DType CType Disc, modalities ≔ □ △ ϕ)

{` Products of discrete types `}

def D.prod (A B : DType) : DType ≔ sig ( fst : A, snd : B )

notation(2) A "×" B ≔ D.prod A B

{` Jdentity type (used in one place since modal fibrancy isn't fully implemented) `}

def eq (X : Disc) (x : X) : X → Disc ≔ data [ rfl. : eq X x x ]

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

{` This one could be a record instead of a datatype, since it's a right adjoint.  But I wasn't able to get the proofs to work that way.  Maybe I haven't quite figured out how to work with negative modalities yet. `}
def □ (A :□| CType) : Disc ≔ data [ □. (_ :□| A) ]

{` Cost object `}

axiom ℂ : DType

{` Linear hom-space `}

def lollipop (A B :□ϕ| DType) : Disc ≔ □ (ϕ A → ϕ B)

notation(0) A "⊸" B ≔ lollipop A B

{` Free and forgetful functors `}

def F (X :△| Disc) : DType ≔ ℂ × △ X

def U (A :□ϕ| DType) : Disc ≔ ℂ ⊸ A

{` Conjugation for the adjunction. `}

def conj (X : Disc) (A :□ϕ| DType) : (F X ⊸ A) → (X → U A) ≔ [
| □. g, x ↦ □. [ ϕ. c ↦ g (ϕ. (c, △. x)) ]]

{` We could inline this into [coconj] as a match directly on [f x] there, but it would be harder to prove things about later since it wouldn't have a nice name, so we break it out as a separate lemma.  Note that both [conj] and [coconj] still do contain another bare match, namely the pattern-matching abstraction inside [□.], but we manage to reason about those without breaking them out (and I'm not sure how to do that either) . `}
def □apply (X Y :ϕ△□| CType) (f :ϕ△| □ (X → Y)) (x : X) : Y
  ≔ match (f :ϕ△| _) [ □. g ↦ g x ]

{` Note that here we use a deep match including a tuple. `}
def coconj (X : Disc) (A :□ϕ| DType) : (X → U A) → (F X ⊸ A)
  ≔ f ↦ □. [ ϕ. (c, △. x) ↦ □apply (ϕ ℂ) (ϕ A) (f x) (ϕ. c) ]

{` And proofs that they are inverse.  The first one is straightforward.  We don't even need to use funext, but we can directly prove a parametric-style equality of functions.  However, it does seem to be important that we can actually match on a tuple rather than just projecting out its components, as otherwise [coconj] doesn't simplify.  There ought to be a way around that, but I haven't figured it out yet. `}

def conj_of_coconj (X : Disc) (A :□ϕ| DType) (f : F X ⊸ A)
  : Id (F X ⊸ A) (coconj X A (conj X A f)) f
  ≔ match f [ □. g ↦ □. (u ⤇ match u.0 [ ϕ. (_, △. _) ↦ ap g u.2 ]) ]

{` The second one is more involved. `}

def coconj_of_conj (X : Disc) (A :□ϕ| DType) (f : X → U A)
  : Id (X → U A) (conj X A (coconj X A f)) f
  ≔ funext X (U A) (conj X A (coconj X A f)) f
      (x ↦
       {` We need to destruct [f x] into [□.] of something so that we can use a higher-dimensional [□.] constructor.  But we need to remember that the result is equal to [f x] for later, so we do a convoy with an equality.  This is also why we used funext, so that it would be the same [f x] appearing on both sides. `}
       match f x
           return fx ↦
                  eq (U A) fx (f x)
                  → Id (U A) (conj X A (coconj X A f) x) fx [
       | □. u ↦ p ↦
           □.
             (c ⤇
              match c.0 [
              | ϕ. c0 ↦
                {` Now we resolve the equality convoy, substituting [□. u] for [f x] on the other side as well. `}
                match (p :ϕ△| _)
                    return r r2 ↦
                           Id (ϕ A) (□apply (ϕ ℂ) (ϕ A) r (ϕ. c0)) (u c.1) [
                | rfl. ↦ ap u c.2]])] rfl.)

{` Possibly decomposing this into a sequence of more basic equivalences would be easier. `}
