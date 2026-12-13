Let-binding tuple patterns

  $ narya -v lettuple.ny -e 'about swap' -e 'about assoc' -e 'about rearrange' -e 'about third' -e 'about unwrap' -e 'about conj' -e 'about unordered'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant triple defined
  
   ￫ info[I0000]
   ￮ constant swap defined
  
   ￫ info[I0000]
   ￮ constant swap_eq defined
  
   ￫ info[I0000]
   ￮ constant snd defined
  
   ￫ info[I0000]
   ￮ constant swap' defined
  
   ￫ info[I0000]
   ￮ constant swap'' defined
  
   ￫ info[I0000]
   ￮ constant first defined
  
   ￫ info[I0000]
   ￮ constant assoc defined
  
   ￫ info[I0000]
   ￮ constant rearrange defined
  
   ￫ info[I0000]
   ￮ constant third defined
  
   ￫ info[I0000]
   ￮ constant wrap defined
  
   ￫ info[I0000]
   ￮ constant unwrap defined
  
   ￫ hint[E1101]
   ￭ $TESTCASE_ROOT/lettuple.ny
   51 |   match a [ true. ↦ b | false. ↦ false. ]
      ^ match will not refine the goal or context (discriminee is let-bound): a
  
   ￫ info[I0000]
   ￮ constant conj defined
  
   ￫ info[I0000]
   ￮ constant fst2 defined
  
   ￫ info[I0000]
   ￮ constant unordered defined
  
   ￫ info[I0000]
   ￮ constant unordered_eq defined
  
  A B u ↦ let (a, b) ≔ u in (b, a)
    : (A : Type) (B : Type) (u : prod A B) → prod B A
  
  A B C u ↦ let ((a, b), c) ≔ u in (a, (b, c))
    : (A : Type) (B : Type) (C : Type) (u : prod (prod A B) C)
      → prod A (prod B C)
  
  A B C u ↦ let (three ≔ c, a, b) ≔ u in (c, b, a)
    : (A : Type) (B : Type) (C : Type) (u : triple A B C) → triple C B A
  
  A B C u ↦ let (𝑥, 𝑦, c) ≔ u in c
    : (A : Type) (B : Type) (C : Type) (u : triple A B C) → C
  
  A u ↦ let (_ ≔ a) ≔ u in a
    : (A : Type) (u : wrap A) → A
  
  u ↦ let (a, b) ≔ u in match a [ false. ↦ false. | true. ↦ b ]
    : (u : prod bool bool) → bool
  
  A B C u ↦ let (a, three ≔ c, b) ≔ u in (c, b, a)
    : (A : Type) (B : Type) (C : Type) (u : triple A B C) → triple C B A
  

The variables appear in hole contexts with their values, and the anonymous variable bound to the value does not appear

  $ narya -v holes.ny
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant hole defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A : Type
     B : Type
     C : Type
     f : A → prod (prod A B) C
     x : A
     a ≔ f x .fst .fst : A
     𝑥 ≔ f x .fst .snd : B (not in scope)
     c ≔ f x .snd : C
     ----------------------------------------------------------------------
     C
  
   ￫ error[E3002]
   ￮ file holes.ny contains open holes
  
  [1]

Modal let-binding of tuple patterns

  $ narya -v modal.ny -e 'about swap'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant swap defined
  
  A B u ↦ let (a, b) :♭| _ ≔ u in (b, a)
    : (A :♭| Type) (B :♭| Type) (u :♭| prod A B) → prod B A
  

  $ narya -v modalholes.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant hole defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A :♭| Type
     B :♭| Type
     u :♭| prod A B
     a ≔ u .fst :♭| A
     b ≔ u .snd :♭| B
     ----------------------------------------------------------------------
     A
  
   ￫ error[E3002]
   ￮ file modalholes.ny contains open holes
  
  [1]

Errors

  $ narya lettuple.ny -e 'def e (A B : Type) (u : prod A B) : A ≔ let (a, b, c) ≔ u in a'
   ￫ error[E0908]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ let (a, b, c) ≔ u in a
     ^ too many un-labeled fields in tuple pattern
  
  [1]

An extra unlabeled component is located at the component.  After an error in the pattern, the body is still checked.

  $ narya lettuple.ny -e 'def e (A B : Type) (u : prod A B) : A ≔
  >   let (a, b,
  >     c) ≔ u in b'
   ￫ error[E0908]
   ￭ command-line exec string
   3 |     c) ≔ u in b
     ^ too many un-labeled fields in tuple pattern
  
   ￫ error[E0401]
   ￭ command-line exec string
   3 |     c) ≔ u in b
     ^ term synthesized type
         B
       but is being checked against type
         A
       unequal head variables:
         B
       does not equal
         A
  
  [1]

  $ narya lettuple.ny -e 'def e (A B C : Type) (u : triple A B C) : A ≔ let (a, b) ≔ u in a'
   ￫ error[E0907]
   ￭ command-line exec string
   1 | def e (A B C : Type) (u : triple A B C) : A ≔ let (a, b) ≔ u in a
     ^ record field 'three' missing in tuple pattern
  
  [1]

  $ narya lettuple.ny -e 'def e (A B C : Type) (u : triple A B C) : A ≔ let (a, b) ≔ u in u'
   ￫ error[E0907]
   ￭ command-line exec string
   1 | def e (A B C : Type) (u : triple A B C) : A ≔ let (a, b) ≔ u in u
     ^ record field 'three' missing in tuple pattern
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def e (A B C : Type) (u : triple A B C) : A ≔ let (a, b) ≔ u in u
     ^ term synthesized type
         triple A B C
       but is being checked against type
         A
       unequal head terms:
         triple
       does not equal
         A
  
  [1]

  $ narya lettuple.ny -e 'def e (A B : Type) (u : prod A B) : A ≔ let (fst ≔ a, foo ≔ b) ≔ u in a'
   ￫ error[E0908]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ let (fst ≔ a, foo ≔ b) ≔ u in a
     ^ field 'foo' in tuple pattern doesn't occur in record type
  
   ￫ error[E0907]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ let (fst ≔ a, foo ≔ b) ≔ u in a
     ^ record field 'snd' missing in tuple pattern
  
  [1]

A component with an invalid label is bound to a failed value, but doesn't take a field from the others.

  $ narya lettuple.ny -e 'def e (A B : Type) (u : prod A B) : A ≔ let (b, foo ≔ c, fst ≔ a) ≔ u in b'
   ￫ error[E0908]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ let (b, foo ≔ c, fst ≔ a) ≔ u in b
     ^ field 'foo' in tuple pattern doesn't occur in record type
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ let (b, foo ≔ c, fst ≔ a) ≔ u in b
     ^ term synthesized type
         B
       but is being checked against type
         A
       unequal head variables:
         B
       does not equal
         A
  
  [1]

  $ narya lettuple.ny -e 'def e (A B : Type) (u : prod A B) : A ≔ let (fst ≔ a, fst ≔ b) ≔ u in a'
   ￫ error[E0904]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ let (fst ≔ a, fst ≔ b) ≔ u in a
     ^ record field 'fst' appears more than once in tuple
  
  [1]

  $ narya lettuple.ny -e 'def e (A : Type) (u : A) : A ≔ let (a, b) ≔ u in a'
   ￫ error[E0906]
   ￭ command-line exec string
   1 | def e (A : Type) (u : A) : A ≔ let (a, b) ≔ u in a
     ^ matching tuple pattern against non-record type A
  
  [1]

  $ narya lettuple.ny -e 'def e (A B : Type) (u : prod A B) : A ≔ let (a, f x) ≔ u in a'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ let (a, f x) ≔ u in a
     ^ parse error: invalid tuple pattern
  
  [1]

  $ narya lettuple.ny -e 'def e (A B : Type) (u : prod A B) : A ≔ let (a, b) ≔ u in b'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ let (a, b) ≔ u in b
     ^ term synthesized type
         B
       but is being checked against type
         A
       unequal head variables:
         B
       does not equal
         A
  
  [1]

  $ narya lettuple.ny -e 'def e (A B : Type) (u : prod (prod A B) A) : A ≔ let ((a, b, c), d) ≔ u in d'
   ￫ error[E0908]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod (prod A B) A) : A ≔ let ((a, b, c), d) ≔ u in d
     ^ too many un-labeled fields in tuple pattern
  
  [1]

Modal fields

  $ narya -v modalfields.ny -e 'about first' -e 'about join'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant first defined
  
   ￫ info[I0000]
   ￮ constant first_eta defined
  
   ￫ info[I0000]
   ￮ constant ♯ defined
  
   ￫ info[I0000]
   ￮ constant join defined
  
   ￫ info[I0000]
   ￮ constant join_tuple defined
  
   ￫ info[I0000]
   ￮ constant first2 defined
  
   ￫ info[I0000]
   ￮ constant first2_eta defined
  
  u ↦ let (p, q) ≔ u in (p, q)
    : (u : M) → M
  
  A x ↦ let (_ ≔ (_ ≔ y)) ≔ x in (_ ≔ y)
    : (A :♯| Type) (x : ♯ (♯ A)) → ♯ A
  

  $ narya -v modalfieldholes.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant ♯ defined
  
   ￫ info[I0000]
   ￮ constant fields defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     u : M
     q ≔ u .b : N
     p ≔ (u :♭| _) .a :♯| N
     ----------------------------------------------------------------------
     N
  
   ￫ info[I0000]
   ￮ constant nested defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     A :♯| Type
     x : ♯ (♯ A)
     y ≔ ((x :♭| _) .♯ :♭| _) .♯ :♯♯| A
     ----------------------------------------------------------------------
     ♯ A
  
   ￫ error[E3002]
   ￮ file modalfieldholes.ny contains open holes
  
  [1]

A modal field that disappears at the dimension of the value must be omitted

  $ narya discretefields.ny -e 'def t : Br N (r0 .snd) (r1 .snd) ≔ let (snd ≔ q) ≔ r2 in q' -e 'echo t'
  r2 .snd
    : N⁽ᵖ⁾ (r0 .snd) (r1 .snd)
  

  $ narya discretefields.ny -e 'def t : Br N (r0 .snd) (r1 .snd) ≔ let (fst ≔ p, q) ≔ r2 in q'
   ￫ error[E1714]
   ￭ command-line exec string
   1 | def t : Br N (r0 .snd) (r1 .snd) ≔ let (fst ≔ p, q) ≔ r2 in q
     ^ field fst must be omitted at this dimension: its modality ♭ is discrete there
  
  [1]

Unlabeled components skip such a field, and naming it explicitly makes only that component fail.

  $ narya discretefields.ny -e 'def t : Br N (r0 .snd) (r1 .snd) ≔ let (_ ≔ q) ≔ r2 in q' -e 'echo t'
  r2 .snd
    : N⁽ᵖ⁾ (r0 .snd) (r1 .snd)
  

  $ narya discretefields.ny -e 'def t : N ≔ let (fst ≔ p, q) ≔ r2 in q'
   ￫ error[E1714]
   ￭ command-line exec string
   1 | def t : N ≔ let (fst ≔ p, q) ≔ r2 in q
     ^ field fst must be omitted at this dimension: its modality ♭ is discrete there
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def t : N ≔ let (fst ≔ p, q) ≔ r2 in q
     ^ term synthesized type
         N⁽ᵖ⁾ (r0 .snd) (r1 .snd)
       but is being checked against type
         N
       unequal head terms:
         N⁽ᵖ⁾
       does not equal
         N
  
  [1]

Evaluation in a higher-dimensional environment projects the degenerated value

  $ narya degenerate.ny -e 'echo refl g a2 .fst' -e 'echo refl g a2 .snd' -e 'echo refl (refl g) (refl a2) .snd'
  ap f a2 .fst
    : Id A (f a0 .fst) (f a1 .fst)
  
  ap f a2 .snd .fst
    : Id B (ap f a2 .fst) (f a0 .snd .fst) (f a1 .snd .fst)
  
  f⁽ᵉᵉ⁾ (refl a2) .snd .fst
    : B⁽ᵉᵉ⁾ (f⁽ᵉᵉ⁾ (refl a2) .fst) (ap f (refl a0) .snd .fst)
        (ap f (refl a1) .snd .fst) (ap f a2 .snd .fst) (ap f a2 .snd .fst)
  

  $ narya modaldegenerate.ny -e 'echo refl get u2 .b' -e 'echo (refl get u2 :♭| _) .a'
  u2 .one
    : N⁽ᵉ⁾ (u0 .one) (u1 .one)
  
  (u2 .two :♭| _) .a
    : N⁽ᵉ⁾ ((u0 .two :♭| _) .a) ((u1 .two :♭| _) .a)
  

including when the modal field disappears at that dimension, at any arity

  $ narya modaldegenerate2.ny -e 'echo rel get u2 .b'
  u2 .one
    : N⁽ᵖ⁾ (u0 .one) (u1 .one)
  

  $ narya modaldegenerate0.ny -e 'echo rel get u2 .b'
  u2 .one
    : N⁽ᵖ⁾ .
  

A let-binding of a tuple pattern can be loaded from a compiled file

  $ narya -v importing.ny
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/degenerate.ny (compiled)
  
  x ↦ let (p, (q, 𝑥)) ≔ f x in (p, q)
    : (x : A) → Σ A B
  
  f a0 .snd .fst
    : B (f a0 .fst)
  
