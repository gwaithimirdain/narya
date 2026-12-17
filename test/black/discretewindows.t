A discrete (nonparametric) modality can be the window of a higher-dimensional match.  The pattern variables are then cubes of variables annotated by that modality, whose dimension is not filtered by it.

  $ cat >prelude.ny <<EOF
  > option parametric p (rel, Br) ≔ 2
  > and modal ≔ spatial (discrete ≔ p)
  > def prod (A B : Type) : Type ≔ data [ pair. (a : A) (b : B) ]
  > def eq (A : Type) (a : A) : A → Type ≔ data [ rfl. : eq A a a ]
  > def fst (A B :♭| Type) (u :♭| prod A B) : A ≔ match u [ pair. a b ↦ a ]
  > def bfst (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1)
  >   : Br A (fst A B u0) (fst A B u1)
  >   ≔ match u2 [ pair. a b ⤇ a.2 ]
  > EOF

  $ narya -v prelude.ny -e 'about bfst'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 2, modal ≔ spatial (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant fst defined
  
   ￫ info[I0000]
   ￮ constant bfst defined
  
  A B u0 u1 u2 ↦ match (u2 :♭| _) [ pair. a b ⤇ a.2 ]
    : (A :♭| Type) (B :♭| Type) (u0 :♭| prod A B) (u1 :♭| prod A B)
      (u2 :♭| prod⁽ᵖ⁾ (Br A) (Br B) u0 u1)
      → Br A (fst A B u0) (fst A B u1)
  

  $ narya -v prelude.ny -e 'def hole (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1) : Br A (fst A B u0) (fst A B u1) ≔ match u2 [ pair. a b ⤇ ? ]'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 2, modal ≔ spatial (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant fst defined
  
   ￫ info[I0000]
   ￮ constant bfst defined
  
   ￫ info[I0000]
   ￮ constant hole defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A :♭| Type
     B :♭| Type
     a.0 :♭| A
     a.1 :♭| A
     a.2 :♭| Br A a.0 a.1
     b.0 :♭| B
     b.1 :♭| B
     b.2 :♭| Br B b.0 b.1
     u0 ≔ pair. a.0 b.0 :♭| prod A B
     u1 ≔ pair. a.1 b.1 :♭| prod A B
     u2 ≔ pair. a.2 b.2 :♭| prod⁽ᵖ⁾ (Br A) (Br B) (pair. a.0 b.0) (pair. a.1 b.1)
     ----------------------------------------------------------------------
     Br A a.0 a.1
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

The whole match can be degenerated, which filters the environment but not the match.

  $ cat >degen.ny <<EOF
  > option parametric p (rel, Br) ≔ 2
  > and modal ≔ spatial (discrete ≔ p)
  > import "prelude"
  > def apb (A B :♭| Type) (a0 a1 :♭| A) (a2 :♭| Br A a0 a1) (b0 b1 :♭| B) (b2 :♭| Br B b0 b1)
  >   : Br (Br A) (rel a0) (rel a1) a2 a2
  >   ≔ rel bfst A B (pair. a0 b0) (pair. a1 b1) (pair. a2 b2)
  > def apeq (A B :♭| Type) (a0 a1 :♭| A) (a2 :♭| Br A a0 a1) (b0 b1 :♭| B) (b2 :♭| Br B b0 b1)
  >   : eq (Br (Br A) (rel a0) (rel a1) a2 a2) (apb A B a0 a1 a2 b0 b1 b2) (rel a2)
  >   ≔ rfl.
  > EOF

  $ narya degen.ny

An argument of a constructor that is itself annotated by a discrete modality is still filtered.  This is also respected when the boundary variables are named explicitly.

  $ cat >boundary.ny <<EOF
  > option parametric p (rel, Br) ≔ 2
  > and modal ≔ spatial (discrete ≔ p)
  > import "prelude"
  > def mix (A B :♭| Type) : Type ≔ data [ mk. (a :♭| A) (b : B) ]
  > def mixb (A B :♭| Type) (u0 u1 :♭| mix A B) (u2 :♭| Br (mix A B) u0 u1) : prod A B
  >   ≔ match u2 [ mk. a b ⤇ pair. a b.0 ]
  > def mixb' (A B :♭| Type) (u0 u1 :♭| mix A B) (u2 :♭| Br (mix A B) u0 u1) : prod A B
  >   ≔ match u2 [ mk. a {b0} {b1} b2 ↦ pair. a b0 ]
  > def named (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1) : prod A A
  >   ≔ match u2 [ pair. {a0} {a1} a2 {b0} {b1} b2 ↦ pair. a0 a1 ]
  > about named
  > EOF

  $ narya boundary.ny
  A B u0 u1 u2 ↦
  match (u2 :♭| _) [ pair. {a0} {a1} a2 {b0} {b1} b2 ↦ pair. a0 a1 ]
    : (A :♭| Type) (B :♭| Type) (u0 :♭| prod A B) (u1 :♭| prod A B)
      (u2 :♭| prod⁽ᵖ⁾ (Br A) (Br B) u0 u1)
      → prod A A
  

  $ narya prelude.ny -e 'def bad (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1) : A ≔ match u2 [ pair. a b ↦ a ]'
   ￫ error[E0510]
   ￭ command-line exec string
   1 | def bad (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1) : A ≔ match u2 [ pair. a b ↦ a ]
     ^ p-dimensional match requires cube abstraction
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def bad (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1) : A ≔ match u2 [ pair. a b ↦ a ]
     ^ term synthesized type
         Br A a.0 a.1
       but is being checked against type
         A
       unequal head terms:
         Br A
       does not equal
         A
  
  [1]

Nested and deep matches, indexed datatypes, nondependent matches, explicit motives, and refutation.

  $ cat >various.ny <<EOF
  > option parametric p (rel, Br) ≔ 2
  > and modal ≔ spatial (discrete ≔ p)
  > import "prelude"
  > def nested (A B C :♭| Type) (u0 u1 :♭| prod (prod A B) C) (u2 :♭| Br (prod (prod A B) C) u0 u1) : prod A A
  >   ≔ match u2 [ pair. {x0} {x1} x2 c ⤇ match x2 [ pair. a b ⤇ pair. a.0 a.1 ] ]
  > def deep (A B C :♭| Type) (u0 u1 :♭| prod (prod A B) C) (u2 :♭| Br (prod (prod A B) C) u0 u1) : prod A A
  >   ≔ match u2 [ pair. (pair. a b) c ⤇ pair. a.0 a.1 ]
  > def same (A B C :♭| Type) (u0 u1 :♭| prod (prod A B) C) (u2 :♭| Br (prod (prod A B) C) u0 u1)
  >   : eq (prod A A) (nested A B C u0 u1 u2) (deep A B C u0 u1 u2)
  >   ≔ match u2 [ pair. (pair. a b) c ⤇ rfl. ]
  > def transport (A :♭| Type) (x0 x1 :♭| A) (x2 :♭| Br A x0 x1) (y0 y1 :♭| A) (y2 :♭| Br A y0 y1)
  >   (p0 :♭| eq A x0 y0) (p1 :♭| eq A x1 y1) (p2 :♭| Br (eq A) x2 y2 p0 p1)
  >   (P : (z0 z1 :♭| A) → Br A z0 z1 → Type) (p : P x0 x1 x2) : P y0 y1 y2
  >   ≔ match p2 [ rfl. ⤇ p ]
  > def nondep (A B :♭| Type) (f :♭| B → prod A A) (b0 b1 :♭| B) (b2 :♭| Br B b0 b1) : prod A A
  >   ≔ match (rel f b2 :♭| _) [ pair. a a' ⤇ pair. a.0 a'.1 ]
  > def motive (A B :♭| Type) (f :♭| B → prod A B) (Q : (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1) → Type)
  >   (q : (a0 a1 :♭| A) (a2 :♭| Br A a0 a1) (b0 b1 :♭| B) (b2 :♭| Br B b0 b1) → Q (pair. a0 b0) (pair. a1 b1) (pair. a2 b2))
  >   (b0 b1 :♭| B) (b2 :♭| Br B b0 b1) : Q (f b0) (f b1) (rel f b2)
  >   ≔ match (rel f b2 :♭| _) return x0 x1 x2 ↦ Q x0 x1 x2 [ pair. a b ⤇ q a.0 a.1 a.2 b.0 b.1 b.2 ]
  > def ∅ : Type ≔ data []
  > def refute (A :♭| Type) (u0 u1 :♭| prod A ∅) (u2 :♭| Br (prod A ∅) u0 u1) : A
  >   ≔ match u2 [ pair. _ _ ⤇ . ]
  > EOF

  $ narya various.ny

The context containing such a cube of variables can be degenerated, to check higher fields and higher comatches.

  $ cat >degctx.ny <<EOF
  > option parametric p (rel, Br) ≔ 2
  > and modal ≔ spatial (discrete ≔ p)
  > import "prelude"
  > def C (A :♭| Type) (P : (a0 a1 :♭| A) (a2 :♭| Br A a0 a1) → Type) (u0 u1 :♭| prod A A) (u2 :♭| Br (prod A A) u0 u1) : Type
  >   ≔ match u2 [ pair. a b ⤇ codata [
  >   | x .fst : P a.0 a.1 a.2
  >   | x .fld.p : P a.0 a.1 a.2 (x.0 .fst) (x.1 .fst) ] ]
  > def proj (A :♭| Type) (P : (a0 a1 :♭| A) (a2 :♭| Br A a0 a1) → Type) (a0 a1 :♭| A) (a2 :♭| Br A a0 a1)
  >   (c0 c1 : C A P (pair. a0 a0) (pair. a1 a1) (pair. a2 a2)) (c2 : Br (C A P (pair. a0 a0) (pair. a1 a1) (pair. a2 a2)) c0 c1)
  >   : Br P a0 a1 a2 (c0 .fst) (c1 .fst)
  >   ≔ c2 .fld.1
  > def mkC (A :♭| Type) (P : (a0 a1 :♭| A) (a2 :♭| Br A a0 a1) → Type) (p : (a0 a1 :♭| A) (a2 :♭| Br A a0 a1) → P a0 a1 a2)
  >   (u0 u1 :♭| prod A A) (u2 :♭| Br (prod A A) u0 u1) : C A P u0 u1 u2
  >   ≔ match u2 [ pair. a b ⤇ [ .fst ↦ p a.0 a.1 a.2 | .fld.p ↦ p a.0 a.1 a.2 ] ]
  > def check (A :♭| Type) (P : (a0 a1 :♭| A) (a2 :♭| Br A a0 a1) → Type) (p : (a0 a1 :♭| A) (a2 :♭| Br A a0 a1) → P a0 a1 a2)
  >   (a0 a1 :♭| A) (a2 :♭| Br A a0 a1)
  >   : eq (Br P a0 a1 a2 (p a0 a1 a2) (p a0 a1 a2)) (rel (mkC A P p (pair. a0 a0) (pair. a1 a1) (pair. a2 a2)) .fld.1) (rel p a0 a1 a2)
  >   ≔ rfl.
  > EOF

  $ narya degctx.ny

A window that is also pellucid allows recursion.

  $ cat >recursive.ny <<EOF
  > option parametric p (rel, Br) ≔ 1
  > and modal ≔ tconn (discrete ≔ p)
  > def List (A : Type) : Type ≔ data [ nil. | cons. (x : A) (xs : List A) ]
  > def eq (A : Disc) (a : A) : A → Disc ≔ data [ rfl. : eq A a a ]
  > def fold (A :◇| Type) (B : Disc) (f : (a0 :◇| A) (a1 :◇| Br A a0) → B → B) (b : B) (u0 :◇| List A) (u1 :◇| Br (List A) u0) : B
  >   ≔ match u1 [ nil. ⤇ b | cons. x xs ⤇ f x.0 x.1 (fold A B f b xs.0 xs.1) ]
  > def check (A :◇| Type) (B : Disc) (f : (a0 :◇| A) (a1 :◇| Br A a0) → B → B) (b : B) (a0 :◇| A) (a1 :◇| Br A a0)
  >   : eq B (fold A B f b (cons. a0 (cons. a0 nil.)) (cons. a1 (cons. a1 nil.))) (f a0 a1 (f a0 a1 b))
  >   ≔ rfl.
  > EOF

  $ narya -v recursive.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 1, modal ≔ tconn (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant List defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant fold defined
  
   ￫ info[I0000]
   ￮ constant check defined
  

In arity zero, there are no boundaries.

  $ cat >nullary.ny <<EOF
  > option parametric p (rel, Br) ≔ 0
  > and modal ≔ spatial (discrete ≔ p)
  > def prod (A B : Type) : Type ≔ data [ pair. (a : A) (b : B) ]
  > def bfst (A B :♭| Type) (u :♭| Br (prod A B) .) : Br A . ≔ match u [ pair. a b ⤇ a ]
  > about bfst
  > def apb (A B :♭| Type) (a :♭| Br A .) (b :♭| Br B .) : Br (Br A .) . ≔ rel bfst A B (pair. a b)
  > def eq (A : Type) (a : A) : A → Type ≔ data [ rfl. : eq A a a ]
  > def red (A B :♭| Type) (a :♭| Br A .) (b :♭| Br B .) : eq (Br A .) (bfst A B (pair. a b)) a ≔ rfl.
  > def apred (A B :♭| Type) (a :♭| Br A .) (b :♭| Br B .) : eq (Br (Br A .) .) (apb A B a b) (rel a) ≔ rfl.
  > EOF

  $ narya -v nullary.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 0, modal ≔ spatial (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant bfst defined
  
  A B u ↦ match (u :♭| _) [ pair. a b ⤇ a.0 ]
    : (A :♭| Type) (B :♭| Type) (u :♭| prod⁽ᵖ⁾ (Br A) (Br B) .) → Br A .
  
   ￫ info[I0000]
   ￮ constant apb defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant red defined
  
   ￫ info[I0000]
   ￮ constant apred defined
  
