  $ narya -v -ambiflector ambiflector.ny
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

  $ narya -ambiflector ambiflector.ny -e "def roundtrip_bad (A : Type) (x : A) : A ≔ counit A x"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def roundtrip_bad (A : Type) (x : A) : A ≔ counit A x
     ^ term synthesized type
         A #ε #η
       but is being checked against type
         A
       unequal head terms:
         A #ε #η
       does not equal
         A
  
  [1]

We get the same error here:

  $ narya -ambiflector -e "def zero (A : Type) (a : A) : A ≔ a #ø"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def zero (A : Type) (a : A) : A ≔ a #ø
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

  $ narya -discrete-ambiflector discrete_ambiflector.ny
  -discrete-ambiflector requires -parametric
  [1]

And -external is not allowed with it.

  $ narya -parametric -direction p,rel,Br -arity 1 -discrete-ambiflector -external discrete_ambiflector.ny
  -external requires a compatible mode theory
  [1]

Since there is a 2-cell (the reflector unit) from the non-discrete identity modality to the
discrete modality ♮, the arity of parametricity must be 1.

  $ narya -parametric -direction p,rel,Br -discrete-ambiflector discrete_ambiflector.ny
  -discrete-ambiflector requires -arity 1
  [1]

Under arity 1, using a ♮-locked argument filters out the parametric dimension, exactly as for
-discrete-tconn's △◇.

  $ narya -v -parametric -direction p,rel,Br -arity 1 -discrete-ambiflector discrete_ambiflector.ny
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

  $ narya -ambiflector -e "axiom A : Type" -e "def z (b : A) : A ≔ b #ø" -e "about z" -e "def i (b : A) : A ≔ b" -e "about i"
  b ↦ b #ø
    : (b : A) → A
  
  b ↦ b
    : (b : A) → A
  

A field variable used behind a lock is displayed with the key of its
self-variable outside it, including in an unequal-heads message where the
heads are compared at the head end of a spine that crosses a modal field.

  $ narya -ambiflector field_var_key.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/field_var_key.ny
   5 | def T : Type ≔ sig ( x : C, p : Id N ((x :♮| _) .fld) ((x :♮| _) .fld), q : Id N ((d .y :♮| _) .fld) ((d .y :♮| _) .fld), r : Id (Id N ((x :♮| _) .fld) ((x :♮| _) .fld)) p q )
     ^ term synthesized type
         N⁽ᵉ⁾ ((d .y :♮| _) .fld) ((d .y :♮| _) .fld)
       but is being checked against type
         N⁽ᵉ⁾ ((x :♮| _) .fld) ((x :♮| _) .fld)
       unequal head terms:
         d
       does not equal
         x
  
  [1]

  $ narya -ambiflector -show-unique-keys field_var_key.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/field_var_key.ny
   5 | def T : Type ≔ sig ( x : C, p : Id N ((x :♮| _) .fld) ((x :♮| _) .fld), q : Id N ((d .y :♮| _) .fld) ((d .y :♮| _) .fld), r : Id (Id N ((x :♮| _) .fld) ((x :♮| _) .fld)) p q )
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

  $ narya -ambiflector -show-implicits -show-unique-keys field_var_key_deg.ny -e "about T" -e "about T'"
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
  
