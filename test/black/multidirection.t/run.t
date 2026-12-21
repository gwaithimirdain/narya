Higher observational type theory, with three added directions of parametricity of arities
2, 1, and 0.

  $ narya -v mixed.ny
   ￫ info[I0100]
   ￮ options set: parametric c (cr) ≔ 0, parametric d (dr) ≔ 1, parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
  refl a
    : Id A a a
  
  rel a
    : Br A a a
  
  dr a
    : dr A a
  
  cr a
    : cr A .
  
  a⁽ᵖᵉ⁾
    : A⁽ᵖᵉ⁾ (refl a) (refl a) (rel a) (rel a)
  
  a⁽ᵉᵖ⁾
    : A⁽ᵉᵖ⁾ (rel a) (rel a) (refl a) (refl a)
  
  a⁽ᵖᵈ⁾
    : A⁽ᵖᵈ⁾ (dr a) (dr a) (rel a)
  
  A⁽ᵈᵖ⁾
    : Type⁽ᵈᵖ⁾ (Br A) (dr A) (dr A)
  
  A⁽ᵈᶜ⁾
    : Type⁽ᵈᶜ⁾ (cr A) .
  
  a⁽ᵉᵖ⁾
    : A⁽ᵉᵖ⁾ (rel a) (rel a) (refl a) (refl a)
  
  a⁽ᵖᵉ⁾
    : A⁽ᵖᵉ⁾ (refl a) (refl a) (rel a) (rel a)
  
  a⁽ᵉᵖ⁾
    : A⁽ᵉᵖ⁾ (rel a) (rel a) (refl a) (refl a)
  
  a⁽ᵉᵈᵖ⁾
    : A⁽ᵉᵈᵖ⁾ a⁽ᵈᵖ⁾ a⁽ᵈᵖ⁾ a⁽ᵉᵖ⁾ a⁽ᵉᵈ⁾ a⁽ᵉᵈ⁾
  
  f⁽ᵖᵈ⁾
    : {𝑥₀₀ : A} {𝑥₀₁ : dr A 𝑥₀₀} {𝑥₁₀ : A} {𝑥₁₁ : dr A 𝑥₁₀}
      {𝑥₂₀ : Br A 𝑥₀₀ 𝑥₁₀} (𝑥₂₁ : A⁽ᵖᵈ⁾ 𝑥₀₁ 𝑥₁₁ 𝑥₂₀)
      →⁽ᵖᵈ⁾ A⁽ᵖᵈ⁾ (dr f 𝑥₀₁) (dr f 𝑥₁₁) (rel f 𝑥₂₀)
  
   ￫ info[I0000]
   ￮ constant h defined
  
  f⁽ᵖᵈ⁾ a⁽ᵖᵈ⁾
    : A⁽ᵖᵈ⁾ (dr f (dr a)) (dr f (dr a)) (rel f (rel a))
  
  f⁽ᵉᶜ⁾
    : {𝑥₀₀ : cr A .} {𝑥₁₀ : cr A .} (𝑥₂₀ : A⁽ᵉᶜ⁾ 𝑥₀₀ 𝑥₁₀ .)
      →⁽ᵉᶜ⁾ A⁽ᵉᶜ⁾ (cr f 𝑥₀₀) (cr f 𝑥₁₀) .
  
   ￫ info[I0000]
   ￮ constant k defined
  
  f⁽ᵉᶜ⁾ a⁽ᵉᶜ⁾
    : A⁽ᵉᶜ⁾ (cr f (cr a)) (cr f (cr a)) .
  
   ￫ info[I0000]
   ￮ constant List defined
  
   ￫ info[I0001]
   ￮ axiom X assumed
  
   ￫ info[I0001]
   ￮ axiom x assumed
  
  cons. (rel x) nil.
    : List⁽ᵖ⁾ (Br X) (cons. x nil.) (cons. x nil.)
  
  cons. x⁽ᵖᵉ⁾ nil.
    : List⁽ᵖᵉ⁾ X⁽ᵖᵉ⁾ {cons. x nil.} {cons. x nil.} (cons. (refl x) nil.)
        {cons. x nil.} {cons. x nil.} (cons. (refl x) nil.)
        (cons. (rel x) nil.) (cons. (rel x) nil.)
  
  cons. (dr x) nil.
    : List⁽ᵈ⁾ (dr X) (cons. x nil.)
  
  cons. (cr x) nil.
    : List⁽ᶜ⁾ (cr X) .
  
  List⁽ᵖ⁾ (Br X)
    : Type⁽ᵖ⁾ (List X) (List X)
  
  List⁽ᵈ⁾ (dr X)
    : Type⁽ᵈ⁾ (List X)
  
  List⁽ᶜ⁾ (cr X)
    : Type⁽ᶜ⁾ .
  
  List⁽ᵖᵉ⁾ X⁽ᵖᵉ⁾
    : Type⁽ᵖᵉ⁾ (List⁽ᵉ⁾ (Id X)) (List⁽ᵉ⁾ (Id X)) (List⁽ᵖ⁾ (Br X))
        (List⁽ᵖ⁾ (Br X))
  
   ￫ info[I0000]
   ￮ constant Gel defined
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom R assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom r assumed
  
  (ungel ≔ r)
    : Gel A B R a b
  

Errors.

  $ narya errors.ny -e 'echo sym (refl a)'
   ￫ error[E0601]
   ￭ command-line exec string
   1 | echo sym (refl a)
     ^ insufficient dimension for argument of degeneracy 'sym':
        e has fewer than 2 directions
  
  [1]

  $ narya errors.ny -e 'echo sym (dr a)'
   ￫ error[E0601]
   ￭ command-line exec string
   1 | echo sym (dr a)
     ^ insufficient dimension for argument of degeneracy 'sym':
        d has fewer than 2 directions
  
  [1]

  $ narya errors.ny -e 'echo a⁽ᵖ¹⁾'
   ￫ error[E0601]
   ￭ command-line exec string
   1 | echo a⁽ᵖ¹⁾
     ^ insufficient dimension for argument of degeneracy 'p1':
        0 has fewer than 1 direction
  
  [1]

A symmetry can't send a position of one direction to a position of another.

  $ narya errors.ny -e 'echo (sym (refl (rel a)) : A⁽ᵖᵉ⁾ (refl a) (refl a) (rel a) (rel a))'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | echo (sym (refl (rel a)) : A⁽ᵖᵉ⁾ (refl a) (refl a) (rel a) (rel a))
     ^ term synthesized type
         A⁽ᵖᵉ⁾ (refl a) (refl a) (rel a) (rel a)
       but is being checked against type
         A⁽ᵉᵖ⁾ (rel a) (rel a) (refl a) (refl a)
       unequal head terms:
         A⁽ᵖᵉ⁾
       does not equal
         A⁽ᵉᵖ⁾
  
  [1]

A higher function can only be applied to arguments whose dimension it is a prefix of.

  $ narya errors.ny -e 'echo rel f (refl (rel a))'
   ￫ error[E0703]
   ￭ command-line exec string
   1 | echo rel f (refl (rel a))
     ^ insufficient dimension of primary argument for higher-dimensional application:
       pe does not factor through p
  
  [1]

  $ narya errors.ny -e 'def h : (A → A)⁽ᵖᵈ⁾ (dr f) (dr f) (rel f) ≔ x ⤇ f⁽ᵖᵈ⁾ x.11'
   ￫ error[E0703]
   ￭ command-line exec string
   1 | def h : (A → A)⁽ᵖᵈ⁾ (dr f) (dr f) (rel f) ≔ x ⤇ f⁽ᵖᵈ⁾ x.11
     ^ insufficient dimension of primary argument for higher-dimensional application:
       d does not factor through pd
  
  [1]

A face of a cube variable is interpreted by the arities of its directions.

  $ narya errors.ny -e 'def h : (A → A)⁽ᵖᵈ⁾ (dr f) (dr f) (rel f) ≔ x ⤇ f⁽ᵖᵈ⁾ x.22'
   ￫ error[E0506]
   ￭ command-line exec string
   1 | def h : (A → A)⁽ᵖᵈ⁾ (dr f) (dr f) (rel f) ≔ x ⤇ f⁽ᵖᵈ⁾ x.22
     ^ invalid face: variable of dimension pd has no face '22'
  
  [1]

  $ narya errors.ny -e 'def k : (A → A)⁽ᵉᶜ⁾ (cr f) (cr f) . ≔ x ⤇ f⁽ᵉᶜ⁾ x.21'
   ￫ error[E0506]
   ￭ command-line exec string
   1 | def k : (A → A)⁽ᵉᶜ⁾ (cr f) (cr f) . ≔ x ⤇ f⁽ᵉᶜ⁾ x.21
     ^ invalid face: variable of dimension ec has no face '21'
  
  [1]

Higher-dimensional types in a dimension containing that of higher observational type theory
must be defined with glue.

  $ narya errors.ny -e 'def G : Type⁽ᵖᵉ⁾ (Id A) (Id A) (Br A) (Br A) ≔ codata [ ]'
   ￫ error[E0100]
   ￭ command-line exec string
   1 | def G : Type⁽ᵖᵉ⁾ (Id A) (Id A) (Br A) (Br A) ≔ codata [ ]
     ^ unimplemented: general higher-dimensional types in HOTT: use glue
  
  [1]

Two higher methods can't share a name, even if they lie in different directions.

  $ narya errors.ny -e 'def T : Type ≔ codata [ x .f.d : A | x .f.p : A ]'
   ￫ error[E1502]
   ￭ command-line exec string
   1 | def T : Type ≔ codata [ x .f.d : A | x .f.p : A ]
     ^ duplicate method in codatatype: f
  
  [1]
