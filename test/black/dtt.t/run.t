  $ narya -v sst.ny
   ￫ info[I0100]
   ￮ options set: parametric d ≔ 1 (external), modal ≔ tconn (discrete ≔ d)
  
   ￫ info[I0000]
   ￮ constant Gel defined
  
   ￫ info[I0000]
   ￮ constant SST defined
  
   ￫ info[I0000]
   ￮ constant 0s defined
  
   ￫ info[I0000]
   ￮ constant 1s defined
  
   ￫ info[I0000]
   ￮ constant 2s defined
  
   ￫ info[I0000]
   ￮ constant 3s defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant Sing defined
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
  A
    : Type
  
   ￫ info[I0001]
   ￮ axiom a₀ assumed
  
   ￫ info[I0001]
   ￮ axiom a₁ assumed
  
  Gel A (y ↦ eq A a₀ y) a₁
    : Type
  
   ￫ info[I0001]
   ￮ axiom a₀₁ assumed
  
   ￫ info[I0001]
   ￮ axiom a₂ assumed
  
   ￫ info[I0001]
   ￮ axiom a₀₂ assumed
  
   ￫ info[I0001]
   ￮ axiom a₁₂ assumed
  
  Gel⁽ᵈ⁾ (Gel A (y ↦ eq A a₀ y)) {y ↦ eq A a₁ y}
    (y ⤇ eq⁽ᵈ⁾ (Gel A (y′ ↦ eq A a₀ y′)) a₀₁ y.1) a₀₂ a₁₂
    : Type
  
   ￫ info[I0001]
   ￮ axiom a₀₁₂ assumed
  
   ￫ info[I0001]
   ￮ axiom a₃ assumed
  
   ￫ info[I0001]
   ￮ axiom a₀₃ assumed
  
   ￫ info[I0001]
   ￮ axiom a₁₃ assumed
  
   ￫ info[I0001]
   ￮ axiom a₀₁₃ assumed
  
   ￫ info[I0001]
   ￮ axiom a₂₃ assumed
  
   ￫ info[I0001]
   ￮ axiom a₀₂₃ assumed
  
   ￫ info[I0001]
   ￮ axiom a₁₂₃ assumed
  
  Gel⁽ᵈᵈ⁾
    (Gel⁽ᵈ⁾ (Gel A (y ↦ eq A a₀ y)) {y ↦ eq A a₁ y}
       (y ⤇ eq⁽ᵈ⁾ (Gel A (y′ ↦ eq A a₀ y′)) a₀₁ y.1)) {y ↦ eq A a₂ y}
    {y ⤇ eq⁽ᵈ⁾ (Gel A (y′ ↦ eq A a₀ y′)) a₀₂ y.1}
    {y ⤇ eq⁽ᵈ⁾ (Gel A (y′ ↦ eq A a₁ y′)) a₁₂ y.1}
    (y ⤇
     eq⁽ᵈᵈ⁾
       (Gel⁽ᵈ⁾ (Gel A (y′ ↦ eq A a₀ y′)) {y′ ↦ eq A a₁ y′}
          (y′ ⤇ eq⁽ᵈ⁾ (Gel A (y″ ↦ eq A a₀ y″)) a₀₁ y′.1)) a₀₁₂ y.11) a₀₁₃
    a₀₂₃ a₁₂₃
    : Type
  
   ￫ info[I0000]
   ￮ constant sst.∅ defined
  
   ￫ info[I0000]
   ￮ constant sst.𝟙 defined
  
   ￫ info[I0000]
   ￮ constant sst.prod defined
  
   ￫ info[I0000]
   ￮ constant sst.Σ defined
  
   ￫ info[I0000]
   ￮ constant sst.const defined
  
   ￫ info[I0000]
   ￮ constant sst.sum defined
  
   ￫ info[I0000]
   ￮ constant sst.discprod defined
  
   ￫ info[I0000]
   ￮ constant ASST defined
  
   ￫ info[I0000]
   ￮ constant asst.Int defined
  
   ￫ info[I0000]
   ￮ constant asst.Fib defined
  
   ￫ info[I0000]
   ￮ constant sst.Fib defined
  
   ￫ info[I0000]
   ￮ constant sst.Fib′ defined
  
   ￫ info[I0000]
   ￮ constant sst.pt defined
  
   ￫ info[I0000]
   ￮ constant sst.hom defined
  
   ￫ info[I0000]
   ￮ constant sst.id defined
  
   ￫ info[I0000]
   ￮ constant sst.comp defined
  
   ￫ info[I0000]
   ￮ constant sst.abort defined
  
   ￫ info[I0000]
   ￮ constant sst.uniq defined
  
   ￫ info[I0000]
   ￮ constant sst.pair defined
  
   ￫ info[I0000]
   ￮ constant sst.abortz defined
  
   ￫ info[I0000]
   ￮ constant sst.const_abort defined
  
   ￫ info[I0000]
   ￮ constant sst.copair defined
  

  $ narya -v sct.ny
   ￫ info[I0100]
   ￮ options set: parametric p ≔ 2, modal ≔ trivial
  
   ￫ info[I0000]
   ￮ constant SCT defined
  
   ￫ info[I0000]
   ￮ constant 0s defined
  
   ￫ info[I0000]
   ￮ constant 1s defined
  
   ￫ info[I0000]
   ￮ constant 2s defined
  
  $ narya -e "option dtt def foo (X:Type) : Type^^(d) X := X^^(d)"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | option dtt def foo (X:Type) : Type^^(d) X := X^^(d)
     ^ use of id variable behind △□ lock requires a key
  
  [1]

We check that a family of mutual definitions can apply external degeneracies to each other.  This was an issue once because they are temporarily defined as "axioms" during definition, and by default axioms don't admit external degeneracies.

  $ narya -v -e "option dtt def X : Type ≔ Type and Y : (x : X) → X⁽ᵈ⁾ x ≔ ?"
   ￫ info[I0100]
   ￮ options set: parametric d ≔ 1 (external), modal ≔ tconn (discrete ≔ d)
  
   ￫ info[I0000]
   ￮ constants defined mutually, containing 1 hole:
       X
       Y
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     (x : Type) → Type⁽ᵈ⁾ x
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

General displayed coinductives

  $ narya -v dcoind.ny
   ￫ info[I0100]
   ￮ options set: parametric d ≔ 1 (external), modal ≔ tconn (discrete ≔ d)
  
   ￫ info[I0000]
   ￮ constant dCoind defined
  

  $ narya -v discrete.ny
   ￫ info[I0100]
   ￮ options set: parametric d ≔ 1 (external), modal ≔ tconn (discrete ≔ d)
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant △ defined
  
   ￫ info[I0000]
   ￮ constant □ defined
  
   ￫ info[I0000]
   ￮ constant △□ defined
  
   ￫ info[I0000]
   ￮ constant △ᵈ defined
  
   ￫ info[I0000]
   ￮ constant △ᵈ_eq defined
  
   ￫ info[I0000]
   ￮ constant △□ᵈ defined
  
   ￫ info[I0000]
   ￮ constant △□ᵈ_eq defined
  
   ￫ info[I0000]
   ￮ constant ◇ defined
  
   ￫ info[I0000]
   ￮ constant △◇ defined
  
   ￫ info[I0000]
   ￮ constant △◇ᵈ defined
  
   ￫ info[I0000]
   ￮ constant △◇ᵈ_eq defined
  

  $ narya -v higher-display.ny
   ￫ info[I0100]
   ￮ options set: parametric d ≔ 1 (external), modal ≔ tconn (discrete ≔ d)
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constants defined mutually:
       ∂
       d
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant ∂0 defined
  
   ￫ info[I0000]
   ￮ constant d0 defined
  
   ￫ info[I0000]
   ￮ constant ∂1 defined
  
   ￫ info[I0000]
   ￮ constant d1 defined
  
   ￫ info[I0000]
   ￮ constant ∂2 defined
  
   ￫ info[I0000]
   ￮ constant d2 defined
  
   ￫ info[I0000]
   ￮ constant ∂3 defined
  
   ￫ info[I0000]
   ￮ constant d3 defined
  

  $ narya -v category.ny
   ￫ info[I0100]
   ￮ options set: parametric d ≔ 1 (external), modal ≔ tconn (discrete ≔ d)
  
   ￫ info[I0000]
   ￮ constant concat defined
  
   ￫ info[I0000]
   ￮ constant inverse defined
  
   ￫ info[I0000]
   ￮ constant concat_p1 defined
  
   ￫ info[I0000]
   ￮ constant J defined
  
   ￫ info[I0000]
   ￮ constant isEquiv defined
  
   ￫ info[I0000]
   ￮ constant isContr defined
  
   ￫ info[I0000]
   ￮ constant Gel defined
  
   ￫ info[I0000]
   ￮ constant Semicat defined
  
   ￫ info[I0000]
   ￮ constant gassoc defined
  
   ￫ info[I0000]
   ￮ constant assoc defined
  
   ￫ info[I0000]
   ￮ constant gassoc_1p_is_concat defined
  
   ￫ info[I0000]
   ￮ constant gassoc_p1_is_concat defined
  
   ￫ info[I0000]
   ￮ constant gpentagon defined
  
   ￫ info[I0000]
   ￮ constant pre_pentagon defined
  
   ￫ info[I0000]
   ￮ constant pentagon defined
  
   ￫ info[I0000]
   ￮ constant isIso defined
  
   ￫ info[I0000]
   ￮ constant isoFrom defined
  
   ￫ info[I0000]
   ￮ constant Cat defined
  
   ￫ info[I0000]
   ￮ constant id defined
  
