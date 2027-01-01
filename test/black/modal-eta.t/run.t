Elements of codatatypes are equal if they become so after applying the keys needed to project all the fields.

  $ cat eta.ny >eta2.ny

  $ narya eta2.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/eta2.ny
   45 | def const_ne (a :♮♮| A) : Id S (const a) (const' a) ≔ refl (const a)
      ^ term synthesized type
          S⁽ᵉ⁾ (const a) (const a)
        but is being checked against type
          S⁽ᵉ⁾ (const a) (const' a)
        unequal head constants:
          const
        does not equal
          const'
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/eta2.ny
   48 | def n_ne (x y : N) : Id N x y ≔ refl x
      ^ term synthesized type
          N⁽ᵉ⁾ x x
        but is being checked against type
          N⁽ᵉ⁾ x y
        unequal head variables:
          x
        does not equal
          y
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/eta2.ny
   53 | def mixed_ne (x : Mixed) : Id Mixed x (x #ø) ≔ refl x
      ^ term synthesized type
          Mixed⁽ᵉ⁾ x x
        but is being checked against type
          Mixed⁽ᵉ⁾ x (x #ø)
        unequal head terms:
          x
        does not equal
          x #ø
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/eta2.ny
   57 | def mixed_proj_ne (x : Mixed) : Id A (x .g) (x #ø .g) ≔ refl (x .g)
      ^ term synthesized type
          Id A (x .g) (x .g)
        but is being checked against type
          Id A (x .g) (x #ø .g)
        unequal head terms:
          x
        does not equal
          x #ø
  
  [1]

  $ cat nofields.ny >nofields2.ny

  $ narya nofields2.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/nofields2.ny
   17 | def some_ne (A : Type) (x y : Some A) : Id (Some A) x y ≔ refl x
      ^ term synthesized type
          Some⁽ᵉ⁾ (Id A) x x
        but is being checked against type
          Some⁽ᵉ⁾ (Id A) x y
        unequal head variables:
          x
        does not equal
          y
  
  [1]

This also works in ambiflection.

  $ cat >ambiflection.ny <<END
  > option modal ≔ ambiflection
  > axiom A : Disc
  > def N : Type ≔ codata [ (x :□| _) .f : A ]
  > def n_eq (x : N) : Id N x (x #ø) ≔ refl x
  > END

  $ narya ambiflection.ny

A field that disappears at some dimension doesn't matter there, for codatatypes as well as for records.

  $ cat >discrete.ny <<END
  > option parametric p (rel) ≔ 2 and modal ≔ spatial (discrete ≔ p)
  > def 𝔹 : Type ≔ data [ true. | false. ]
  > def R : Type ≔ sig ( (x :♭| _) .f : 𝔹 )
  > def C : Type ≔ codata [ (x :♭| _) .f : 𝔹 ]
  > def r_ne (P : R → Type) (x y : R) (p : P x) : P y ≔ p
  > def c_ne (P : C → Type) (x y : C) (p : P x) : P y ≔ p
  > def r_eq (x y : R) (P : rel R x y → Type) (u v : rel R x y) (p : P u) : P v ≔ p
  > def c_eq (x y : C) (P : rel C x y → Type) (u v : rel C x y) (p : P u) : P v ≔ p
  > END

  $ narya discrete.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/discrete.ny
   5 | def r_ne (P : R → Type) (x y : R) (p : P x) : P y ≔ p
     ^ term synthesized type
         P x
       but is being checked against type
         P y
       unequal head variables:
         x
       does not equal
         y
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/discrete.ny
   6 | def c_ne (P : C → Type) (x y : C) (p : P x) : P y ≔ p
     ^ term synthesized type
         P x
       but is being checked against type
         P y
       unequal head variables:
         x
       does not equal
         y
  
  [1]

Arity zero

  $ cat >arity0.ny <<END
  > option parametric p ≔ 0 and modal ≔ ambiflector
  > axiom A : Type
  > def N : Type ≔ codata [ (x :♮| _) .f : A ]
  > def eq (P : N⁽ᵖ⁾ . → Type) (x : N⁽ᵖ⁾ .) (p : P x) : P (x #ø) ≔ p
  > def One : Type ≔ codata [ ]
  > def one_eq (P : One⁽ᵖ⁾ . → Type) (x y : One⁽ᵖ⁾ .) (p : P x) : P y ≔ p
  > END

  $ narya arity0.ny
