The counit ○△□ ⇒ 1 and its whiskering ○△□○ ⇒ ○, the isomorphism 1 ≅ □○△,
normalization, and the negative □ operator using the sinister modality ○△.

  $ narya -v lfc.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ left factored coreflection
  
   ￫ info[I0000]
   ￮ constant counit defined
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant counit○ defined
  
   ￫ info[I0000]
   ￮ constant □○△ defined
  
   ￫ info[I0000]
   ￮ constant eta defined
  
   ￫ info[I0000]
   ￮ constant eta_inv defined
  
   ￫ info[I0000]
   ￮ constant norm defined
  
   ￫ info[I0000]
   ￮ constant △□○ defined
  
   ￫ info[I0000]
   ￮ constant norm2 defined
  
   ￫ info[I0000]
   ￮ constant □ defined
  
   ￫ info[I0000]
   ￮ constant box defined
  
   ￫ info[I0000]
   ￮ constant unbox defined
  
   ￫ info[I0000]
   ￮ constant unbox_box defined
  

There is no cell △□○ ⇒ 1 on DomType.

  $ narya -e "option modal ≔ left factored coreflection" -e "axiom A : DomType" -e "def bad (x :△□○| A) : A ≔ x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (x :△□○| A) : A ≔ x
     ^ use of △□○ variable behind id lock requires a key
  
  [1]

Nor 1 ⇒ △□○.

  $ narya -e "option modal ≔ left factored coreflection" -e "axiom A : DomType" -e "def △□○ (A :△□○| DomType) : DomType ≔ data [ △□○. (_ :△□○| A) ]" -e "def bad (x : A) : △□○ A ≔ △□○. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (x : A) : △□○ A ≔ △□○. x
     ^ use of id variable behind △□○ lock requires a key
  
  [1]

Nor 1 ⇒ ○△□ on CodType (the counit is not invertible).

  $ narya -e "option modal ≔ left factored coreflection" -e "def bad (A : CodType) (x :○△□| A) : A ≔ x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A : CodType) (x :○△□| A) : A ≔ x
     ^ use of id variable behind ○△□ lock requires a key
  
  [1]

Nor ○ ⇒ ○△□○.

  $ narya -e "option modal ≔ left factored coreflection" -e "axiom A : DomType" -e "def ○△□○ (A :○△□○| DomType) : CodType ≔ data [ c. (_ :○△□○| A) ]" -e "def bad (x :○| A) : ○△□○ A ≔ c. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (x :○| A) : ○△□○ A ≔ c. x
     ^ use of ○ variable behind ○△□○ lock requires a key
  
  [1]

Only ○△ is sinister, not its factors.

  $ narya -e "option modal ≔ left factored coreflection" -e "def bad : Disc ≔ codata [ (_ :△| _) .f : DomType ]"
   ￫ error[E1711]
   ￭ command-line exec string
   1 | def bad : Disc ≔ codata [ (_ :△| _) .f : DomType ]
     ^ modal field annotation △ is not sinister
  
  [1]

  $ narya -e "option modal ≔ left factored coreflection" -e "def bad : DomType ≔ codata [ (_ :○| _) .f : CodType ]"
   ￫ error[E1711]
   ￭ command-line exec string
   1 | def bad : DomType ≔ codata [ (_ :○| _) .f : CodType ]
     ^ modal field annotation ○ is not sinister
  
  [1]

The modes and modalities can be renamed.

  $ narya -e "option modal ≔ left factored coreflection (modes ≔ D C S, modalities ≔ b t c)" -e "def counit (A :c t b| C) (x :c t b| A) : A ≔ x" -e "echo counit"
  counit
    : (A :ctb| C) (x :ctb| A) → A
  

  $ narya -v cost.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ left factored coreflection (modes ≔ DType CType Disc, modalities ≔ □ △ ϕ)
  
   ￫ info[I0000]
   ￮ constant D.prod defined
  
   ￫ info[I0002]
   ￮ notation «_ × _» defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant funext defined
  
   ￫ info[I0000]
   ￮ constant ϕ defined
  
   ￫ info[I0000]
   ￮ constant △ defined
  
   ￫ info[I0000]
   ￮ constant □ defined
  
   ￫ info[I0001]
   ￮ axiom ℂ assumed
  
   ￫ info[I0000]
   ￮ constant lollipop defined
  
   ￫ info[I0002]
   ￮ notation «_ ⊸ _» defined
  
   ￫ info[I0000]
   ￮ constant F defined
  
   ￫ info[I0000]
   ￮ constant U defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/cost.ny
   54 | | □. g, x ↦ □. [ ϕ. c ↦ g (ϕ. (c, △. x)) ]]
      ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant conj defined
  
   ￫ info[I0000]
   ￮ constant □apply defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/cost.ny
   62 |   ≔ f ↦ □. [ ϕ. (c, △. x) ↦ □apply (ϕ ℂ) (ϕ A) (f x) (ϕ. c) ]
      ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant coconj defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/cost.ny
   68 |   ≔ match f [ □. g ↦ □. (u ⤇ match u.0 [ ϕ. (_, △. _) ↦ ap g u.2 ]) ]
      ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant conj_of_coconj defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/cost.ny
   77 |        match f x
   78 |            return fx ↦
   79 |                   eq (U A) fx (f x)
   80 |                   → Id (U A) (conj X A (coconj X A f) x) fx [
   81 |        | □. u ↦ p ↦
   82 |            □.
   83 |              (c ⤇
   84 |               match c.0 [
   85 |               | ϕ. c0 ↦
   86 |                 {` Now we resolve the equality convoy, substituting [□. u] for [f x] on the other side as well. `}
   87 |                 match (p :ϕ△| _)
   88 |                     return r r2 ↦
   89 |                            Id (ϕ A) (□apply (ϕ ℂ) (ϕ A) r (ϕ. c0)) (u c.1) [
   90 |                 | rfl. ↦ ap u c.2]])] rfl.)
      ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/cost.ny
   84 |               match c.0 [
   85 |               | ϕ. c0 ↦
   86 |                 {` Now we resolve the equality convoy, substituting [□. u] for [f x] on the other side as well. `}
   87 |                 match (p :ϕ△| _)
   88 |                     return r r2 ↦
   89 |                            Id (ϕ A) (□apply (ϕ ℂ) (ϕ A) r (ϕ. c0)) (u c.1) [
   90 |                 | rfl. ↦ ap u c.2]])] rfl.)
      ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant coconj_of_conj defined
  
