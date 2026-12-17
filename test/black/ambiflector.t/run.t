  $ narya -v ambiflector.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ ambiflector
  
   ￫ info[I0000]
   ￮ constant counit defined
  
   ￫ info[I0000]
   ￮ constant sharp defined
  
   ￫ info[I0000]
   ￮ constant wsh defined
  
   ￫ info[I0000]
   ￮ constant ss defined
  
   ￫ info[I0000]
   ￮ constant wss defined
  
   ￫ info[I0000]
   ￮ constant ss2 defined
  
   ￫ info[I0000]
   ￮ constant wss2 defined
  
   ￫ info[I0000]
   ￮ constant ss3 defined
  
   ￫ info[I0000]
   ￮ constant wss3 defined
  
   ￫ info[I0000]
   ￮ constant ss4 defined
  
   ￫ info[I0000]
   ￮ constant wss4 defined
  
   ￫ info[I0000]
   ￮ constant roundtrip_good defined
  
   ￫ info[I0000]
   ￮ constant roundtrip_good_ok defined
  
   ￫ info[I0000]
   ￮ constant ♮ defined
  
   ￫ info[I0000]
   ￮ constant mk defined
  
   ￫ info[I0000]
   ￮ constant unmk defined
  
   ￫ info[I0000]
   ￮ constant unmk_mk defined
  
   ￫ info[I0000]
   ￮ constant zero defined
  
   ￫ info[I0000]
   ￮ constant zero♮ defined
  


The composite unit-then-counit, id ⇒ ♮ ⇒ id, is "zero", not the identity: applying counit to a
genuinely plain value (which needs the unit inserted first) does not typecheck.
The error message shows the inserted key as a composite of the unit η and the counit ε, i.e. zero (ø).

  $ narya ambiflector.ny -e "def roundtrip_bad (A : Type) (x : A) : A ≔ counit A x"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def roundtrip_bad (A : Type) (x : A) : A ≔ counit A x
     ^ term synthesized type
         A #η #ε
       but is being checked against type
         A
       unequal head terms:
         A #η #ε
       does not equal
         A
  
  [1]

We get the same error here:

  $ narya -e "option modal ≔ ambiflector def zero (A : Type) (a : A) : A ≔ a #ø"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | option modal ≔ ambiflector def zero (A : Type) (a : A) : A ≔ a #ø
     ^ term synthesized type
         A #ø
       but is being checked against type
         A
       unequal head terms:
         A #ø
       does not equal
         A
  
  [1]

The nonparametric ambiflector mode theory currently requires -parametric.

  $ narya -e "option modal ≔ ambiflector (discrete ≔ p) echo 1"
   ￫ error[E2325]
   ￭ command-line exec string
   1 | option modal ≔ ambiflector (discrete ≔ p) echo 1
     ^ 'discrete' clause names direction p, but there is no 'parametric' setting for it
  
  [1]

And -external is not allowed with it.

  $ narya -e "option parametric p (rel, Br) ≔ 1 (external) and modal ≔ ambiflector (discrete ≔ p) echo 1"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option parametric p (rel, Br) ≔ 1 (external) and modal ≔ ambiflector (discrete ≔ p) echo 1
     ^ invalid type theory options:
       external parametricity requires a compatible mode theory, not discrete ambiflector
  
  [1]

Since there is a 2-cell (the reflector unit) from the non-discrete identity modality to the
discrete modality ♮, the arity of parametricity must be 1.

  $ narya -e "option parametric p (rel, Br) ≔ 2 and modal ≔ ambiflector (discrete ≔ p) echo 1"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option parametric p (rel, Br) ≔ 2 and modal ≔ ambiflector (discrete ≔ p) echo 1
     ^ invalid type theory options:
       the discrete ambiflector mode theory requires arity 1
  
  [1]

Under arity 1, using a ♮-locked argument filters out the parametric dimension, exactly as for
-discrete-tconn's △◇.

  $ narya -v discrete_ambiflector.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 1, modal ≔ ambiflector (discrete ≔ p)
  
   ￫ info[I0001]
   ￮ axiom X assumed
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0001]
   ￮ axiom x₀ assumed
  
   ￫ info[I0001]
   ￮ axiom x₁ assumed
  
  rel (x ↦ f x (a x)) x₁
    : Br B (f x₀ (a x₀))
  
  rel f x₁ (a x₀)
    : Br B (f x₀ (a x₀))
  


The zero key is displayed, since elaboration would insert the identity rather than zero; but an identity key isn't.

  $ narya -e "option modal ≔ ambiflector axiom A : Type" -e "def z (b : A) : A ≔ b #ø" -e "about z" -e "def i (b : A) : A ≔ b" -e "about i"
  b ↦ b #ø
    : (b : A) → A
  
  b ↦ b
    : (b : A) → A
  

A field variable used behind a lock is displayed with the key of its
self-variable outside it, including in an unequal-heads message where the
heads are compared at the head end of a spine that crosses a modal field.

  $ narya field_var_key.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/field_var_key.ny
   7 | def T : Type ≔ sig ( x : C, p : Id N ((x :♮| _) .fld) ((x :♮| _) .fld), q : Id N ((d .y :♮| _) .fld) ((d .y :♮| _) .fld), r : Id (Id N ((x :♮| _) .fld) ((x :♮| _) .fld)) p q )
     ^ term synthesized type
         N⁽ᵉ⁾ ((d .y :♮| _) .fld) ((d .y :♮| _) .fld)
       but is being checked against type
         N⁽ᵉ⁾ ((x :♮| _) .fld) ((x :♮| _) .fld)
       unequal head terms:
         d
       does not equal
         x
  
  [1]

  $ narya -show-unique-keys field_var_key.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/field_var_key.ny
   7 | def T : Type ≔ sig ( x : C, p : Id N ((x :♮| _) .fld) ((x :♮| _) .fld), q : Id N ((d .y :♮| _) .fld) ((d .y :♮| _) .fld), r : Id (Id N ((x :♮| _) .fld) ((x :♮| _) .fld)) p q )
     ^ term synthesized type
         N⁽ᵉ⁾ ((d .y :♮| _) .fld) ((d .y :♮| _) .fld)
       but is being checked against type
         N⁽ᵉ⁾ ((x #η :♮| _) .fld) ((x #η :♮| _) .fld)
       unequal head terms:
         d
       does not equal
         x #η
  
  [1]

A degenerated field variable with a key is read back with the projection
inside the degeneracy and key, as the elaborator produces it.  So in
self-variable syntax (here because a field name clashes with a parameter)
they are displayed on the projection.

  $ narya -show-implicits -show-unique-keys field_var_key_deg.ny -e "about T" -e "about T'"
  sig (
    x : C,
    p : N⁽ᵉᵉᵉ⁾ {(x #η :♮| _) .fld} {(x #η :♮| _) .fld}
          {(refl x #η :♮| _) .fld} {(x #η :♮| _) .fld} {(x #η :♮| _) .fld}
          {(refl x #η :♮| _) .fld} {(refl x #η :♮| _) .fld}
          {(refl x #η :♮| _) .fld} ((refl (refl (x #η)) :♮| _) .fld)
          {(x #η :♮| _) .fld} {(x #η :♮| _) .fld} {(refl x #η :♮| _) .fld}
          {(x #η :♮| _) .fld} {(x #η :♮| _) .fld} {(refl x #η :♮| _) .fld}
          {(refl x #η :♮| _) .fld} {(refl x #η :♮| _) .fld}
          ((refl (refl (x #η)) :♮| _) .fld) {(refl x #η :♮| _) .fld}
          {(refl x #η :♮| _) .fld} ((refl (refl (x #η)) :♮| _) .fld)
          {(refl x #η :♮| _) .fld} {(refl x #η :♮| _) .fld}
          ((refl (refl (x #η)) :♮| _) .fld) ((refl (refl (x #η)) :♮| _) .fld)
          ((refl (refl (x #η)) :♮| _) .fld) )
    : Type
  
  x ↦
  sig (
    𝑥 .x : C,
    𝑥 .p : N⁽ᵉᵉᵉ⁾ {(𝑥 .x #η :♮| _) .fld} {(𝑥 .x #η :♮| _) .fld}
             {(refl (𝑥 .x) #η :♮| _) .fld} {(𝑥 .x #η :♮| _) .fld}
             {(𝑥 .x #η :♮| _) .fld} {(refl (𝑥 .x) #η :♮| _) .fld}
             {(refl (𝑥 .x) #η :♮| _) .fld} {(refl (𝑥 .x) #η :♮| _) .fld}
             ((refl (refl (𝑥 .x #η)) :♮| _) .fld) {(𝑥 .x #η :♮| _) .fld}
             {(𝑥 .x #η :♮| _) .fld} {(refl (𝑥 .x) #η :♮| _) .fld}
             {(𝑥 .x #η :♮| _) .fld} {(𝑥 .x #η :♮| _) .fld}
             {(refl (𝑥 .x) #η :♮| _) .fld} {(refl (𝑥 .x) #η :♮| _) .fld}
             {(refl (𝑥 .x) #η :♮| _) .fld}
             ((refl (refl (𝑥 .x #η)) :♮| _) .fld)
             {(refl (𝑥 .x) #η :♮| _) .fld} {(refl (𝑥 .x) #η :♮| _) .fld}
             ((refl (refl (𝑥 .x #η)) :♮| _) .fld)
             {(refl (𝑥 .x) #η :♮| _) .fld} {(refl (𝑥 .x) #η :♮| _) .fld}
             ((refl (refl (𝑥 .x #η)) :♮| _) .fld)
             ((refl (refl (𝑥 .x #η)) :♮| _) .fld)
             ((refl (refl (𝑥 .x #η)) :♮| _) .fld) )
    : (x : N) → Type
  
  $ narya -v key_type_arg.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ ambiflector
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant t defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A : Type
     x :♮| N A
     P : N (A #η #ε) → Type
     ----------------------------------------------------------------------
     N A
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     A : Type
     x :♮| N A
     P : N (A #η #ε) → Type
     ----------------------------------------------------------------------
     P (_ ≔ (t A x P .fst :♮| _) .♮)
  
   ￫ error[E3002]
   ￮ file key_type_arg.ny contains open holes
  
  [1]
