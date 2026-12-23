Transport and lifting in function types are computed for each modality by OCaml code (see lib/core/fibrancy_pi.ml).  Here we check that the results are equal to the definitions that can be given in Narya itself, for generic families of types and functions, and that those definitions are well-typed.  The same definitions work for all modalities that aren't discrete, so we substitute various ones into a template.

  $ check () {
  >   sed -e "s/THEORY/$1/; s/MODALITY/$2/g; s/CODOMAIN/$4/g; s/DOMAIN/$3/g" template >check.ny
  >   narya check.ny
  > }

The identity modality:

  $ sed -e "s/ and modal ≔ THEORY//; s/ :MODALITY|/ :/g; s/CODOMAIN/Type/g; s/DOMAIN/Type/g" template >check.ny
  $ narya check.ny

Endo-modalities:

  $ check spatial ♭ Type Type
  $ check spatial ♯ Type Type

Modalities between different modes:

  $ check adjunction △ Disc Type
  $ check adjunction □ Type Disc

Composites of generating modalities:

  $ check adjunction △□ Type Type
  $ check tconn △◇ Type Type
  $ check adjunction △□△ Disc Type

Other arities of parametricity:

  $ narya unary.ny
  $ narya nullary.ny
  $ narya ternary.ny

When the modality is discrete in a direction, the bridge types in that direction have a different form:

  $ narya discrete.ny
  $ narya discrete-unary.ny
  $ narya discrete-nullary.ny

Some specific function types:

  $ narya nested.ny
  a1 a1′ a1″ ↦ Id B .trr (f (Id A .trl a1) (Id B .trl a1′) (Id A .trl a1″))
    : (x :♭| A) (y :♯| B) (z : A) → B
  
  a a′ a″ ⤇
  B⁽ᵉᵉᵉ⁾
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.01) .liftl a.02)
         (B⁽ᵉᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.01) .liftl a′.02)
         (A⁽ᵉᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.01) .liftl a″.02))
      (g⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.10) (Id A .liftl a.11) .liftl a.12)
         (B⁽ᵉᵉ⁾ (Id B .liftl a′.10) (Id B .liftl a′.11) .liftl a′.12)
         (A⁽ᵉᵉ⁾ (Id A .liftl a″.10) (Id A .liftl a″.11) .liftl a″.12))
      (ap i (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.10) .liftl a.20)
         (B⁽ᵉᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.10) .liftl a′.20)
         (A⁽ᵉᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.10) .liftl a″.20))
      (ap j (A⁽ᵉᵉ⁾ (Id A .liftl a.01) (Id A .liftl a.11) .liftl a.21)
         (B⁽ᵉᵉ⁾ (Id B .liftl a′.01) (Id B .liftl a′.11) .liftl a′.21)
         (A⁽ᵉᵉ⁾ (Id A .liftl a″.01) (Id A .liftl a″.11) .liftl a″.21))
  .trr
    (s
       (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.01) .liftl a.02)
            (A⁽ᵉᵉ⁾ (Id A .liftl a.10) (Id A .liftl a.11) .liftl a.12)
            (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.10) .liftl a.20)
            (A⁽ᵉᵉ⁾ (Id A .liftl a.01) (Id A .liftl a.11) .liftl a.21)
        .trl a.22)
       (B⁽ᵉᵉᵉ⁾ (B⁽ᵉᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.01) .liftl a′.02)
            (B⁽ᵉᵉ⁾ (Id B .liftl a′.10) (Id B .liftl a′.11) .liftl a′.12)
            (B⁽ᵉᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.10) .liftl a′.20)
            (B⁽ᵉᵉ⁾ (Id B .liftl a′.01) (Id B .liftl a′.11) .liftl a′.21)
        .trl a′.22)
       (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.01) .liftl a″.02)
            (A⁽ᵉᵉ⁾ (Id A .liftl a″.10) (Id A .liftl a″.11) .liftl a″.12)
            (A⁽ᵉᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.10) .liftl a″.20)
            (A⁽ᵉᵉ⁾ (Id A .liftl a″.01) (Id A .liftl a″.11) .liftl a″.21)
        .trl a″.22))
    : {x₀₀ :♭| A} {x₀₁ :♭| A} {x₀₂ :♭| Id A x₀₀ x₀₁} {x₁₀ :♭| A} {x₁₁ :♭| A}
      {x₁₂ :♭| Id A x₁₀ x₁₁} {x₂₀ :♭| Id A x₀₀ x₁₀} {x₂₁ :♭| Id A x₀₁ x₁₁}
      (x₂₂ :♭| A⁽ᵉᵉ⁾ x₀₂ x₁₂ x₂₀ x₂₁) {y₀₀ :♯| B} {y₀₁ :♯| B}
      {y₀₂ :♯| Id B y₀₀ y₀₁} {y₁₀ :♯| B} {y₁₁ :♯| B} {y₁₂ :♯| Id B y₁₀ y₁₁}
      {y₂₀ :♯| Id B y₀₀ y₁₀} {y₂₁ :♯| Id B y₀₁ y₁₁}
      (y₂₂ :♯| B⁽ᵉᵉ⁾ y₀₂ y₁₂ y₂₀ y₂₁) {z₀₀ : A} {z₀₁ : A}
      {z₀₂ : Id A z₀₀ z₀₁} {z₁₀ : A} {z₁₁ : A} {z₁₂ : Id A z₁₀ z₁₁}
      {z₂₀ : Id A z₀₀ z₁₀} {z₂₁ : Id A z₀₁ z₁₁} (z₂₂ : A⁽ᵉᵉ⁾ z₀₂ z₁₂ z₂₀ z₂₁)
      →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f x₀₂ y₀₂ z₀₂) (ap g x₁₂ y₁₂ z₁₂) (i x₂₀ y₂₀ z₂₀)
              (j x₂₁ y₂₁ z₂₁)
  
  a a′ a″ ⤇
  B⁽ᵖᵉ⁾ (ap f (Id A .liftl a.0) (Id B .liftl a′.0) (Id A .liftl a″.0))
      (ap g (Id A .liftl a.1) (Id B .liftl a′.1) (Id A .liftl a″.1))
  .trr
    (b (A⁽ᵖᵉ⁾ (Id A .liftl a.0) (Id A .liftl a.1) .trl a.2)
       (B⁽ᵖᵉ⁾ (Id B .liftl a′.0) (Id B .liftl a′.1) .trl a′.2)
       (A⁽ᵖᵉ⁾ (Id A .liftl a″.0) (Id A .liftl a″.1) .trl a″.2))
    : {x₀ :♭| A} {x₁ :♭| A} (x₂ :♭| Br A x₀ x₁) {y₀ :♯| B} {y₁ :♯| B}
      (y₂ :♯| Br B y₀ y₁) {z₀ : A} {z₁ : A} (z₂ : Br A z₀ z₁)
      →⁽ᵖ⁾ Br B (f x₀ y₀ z₀) (g x₁ y₁ z₁)
  
  a a′ a″ ⤇
  B⁽ᵖᵉᵉ⁾
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.01) .liftl a.02)
         (B⁽ᵉᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.01) .liftl a′.02)
         (A⁽ᵉᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.01) .liftl a″.02))
      (g⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.10) (Id A .liftl a.11) .liftl a.12)
         (B⁽ᵉᵉ⁾ (Id B .liftl a′.10) (Id B .liftl a′.11) .liftl a′.12)
         (A⁽ᵉᵉ⁾ (Id A .liftl a″.10) (Id A .liftl a″.11) .liftl a″.12))
      (ap b (A⁽ᵖᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.10) .liftl a.20)
         (B⁽ᵖᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.10) .liftl a′.20)
         (A⁽ᵖᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.10) .liftl a″.20))
      (ap c (A⁽ᵖᵉ⁾ (Id A .liftl a.01) (Id A .liftl a.11) .liftl a.21)
         (B⁽ᵖᵉ⁾ (Id B .liftl a′.01) (Id B .liftl a′.11) .liftl a′.21)
         (A⁽ᵖᵉ⁾ (Id A .liftl a″.01) (Id A .liftl a″.11) .liftl a″.21))
  .trr
    (bb
       (A⁽ᵖᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.01) .liftl a.02)
            (A⁽ᵉᵉ⁾ (Id A .liftl a.10) (Id A .liftl a.11) .liftl a.12)
            (A⁽ᵖᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.10) .liftl a.20)
            (A⁽ᵖᵉ⁾ (Id A .liftl a.01) (Id A .liftl a.11) .liftl a.21)
        .trl a.22)
       (B⁽ᵖᵉᵉ⁾ (B⁽ᵉᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.01) .liftl a′.02)
            (B⁽ᵉᵉ⁾ (Id B .liftl a′.10) (Id B .liftl a′.11) .liftl a′.12)
            (B⁽ᵖᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.10) .liftl a′.20)
            (B⁽ᵖᵉ⁾ (Id B .liftl a′.01) (Id B .liftl a′.11) .liftl a′.21)
        .trl a′.22)
       (A⁽ᵖᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.01) .liftl a″.02)
            (A⁽ᵉᵉ⁾ (Id A .liftl a″.10) (Id A .liftl a″.11) .liftl a″.12)
            (A⁽ᵖᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.10) .liftl a″.20)
            (A⁽ᵖᵉ⁾ (Id A .liftl a″.01) (Id A .liftl a″.11) .liftl a″.21)
        .trl a″.22))
    : {x₀₀ :♭| A} {x₀₁ :♭| A} {x₀₂ :♭| Id A x₀₀ x₀₁} {x₁₀ :♭| A} {x₁₁ :♭| A}
      {x₁₂ :♭| Id A x₁₀ x₁₁} {x₂₀ :♭| Br A x₀₀ x₁₀} {x₂₁ :♭| Br A x₀₁ x₁₁}
      (x₂₂ :♭| A⁽ᵖᵉ⁾ x₀₂ x₁₂ x₂₀ x₂₁) {y₀₀ :♯| B} {y₀₁ :♯| B}
      {y₀₂ :♯| Id B y₀₀ y₀₁} {y₁₀ :♯| B} {y₁₁ :♯| B} {y₁₂ :♯| Id B y₁₀ y₁₁}
      {y₂₀ :♯| Br B y₀₀ y₁₀} {y₂₁ :♯| Br B y₀₁ y₁₁}
      (y₂₂ :♯| B⁽ᵖᵉ⁾ y₀₂ y₁₂ y₂₀ y₂₁) {z₀₀ : A} {z₀₁ : A}
      {z₀₂ : Id A z₀₀ z₀₁} {z₁₀ : A} {z₁₁ : A} {z₁₂ : Id A z₁₀ z₁₁}
      {z₂₀ : Br A z₀₀ z₁₀} {z₂₁ : Br A z₀₁ z₁₁} (z₂₂ : A⁽ᵖᵉ⁾ z₀₂ z₁₂ z₂₀ z₂₁)
      →⁽ᵖᵉ⁾ B⁽ᵖᵉ⁾ (ap f x₀₂ y₀₂ z₀₂) (ap g x₁₂ y₁₂ z₁₂) (b x₂₀ y₂₀ z₂₀)
              (c x₂₁ y₂₁ z₂₁)
  
  a1 ↦ Id B .trr (q (a0 ↦ Id B .trl (a1 (Id A .trr a0))))
    : (k :♭| (x :♭| A) → B) → B
  
  a ⤇
  B⁽ᵉᵉ⁾
      (ap q {a.0} {a0 ↦ Id B .trl (a.1 (Id A .trr a0))}
         (a′ ⤇
          B⁽ᵉᵉ⁾ (a.2 (Id A .liftr a′.0))
              (B⁽ᵉᵉ⁾ (B⁽ᵉᵉ⁾ .trl.1 (ap a.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a′.1))))
                   (ap a.1
                      (A⁽ᵉᵉ⁾ (Id A .liftr a′.1) (Id A .liftr a′.1)
                       .trr (refl a′.1)))
               .trl (Id B .liftl (a.1 (Id A .trr a′.1))))
          .trl
            (ap a.1 (A⁽ᵉᵉ⁾ (Id A .liftr a′.0) (Id A .liftr a′.1) .trr a′.2))))
      (B⁽ᵉᵉ⁾ .trr.1
         (ap q {a0 ↦ Id B .trl (a.1 (Id A .trr a0))}
            {a0 ↦ Id B .trl (a.1 (Id A .trr a0))}
            (a0 ⤇ B⁽ᵉᵉ⁾ .trl.1 (ap a.1 (A⁽ᵉᵉ⁾ .trr.1 a0.2)))))
  .trl (Id B .liftr (q (a0 ↦ Id B .trl (a.1 (Id A .trr a0)))))
    : {k₀ :♭| (x :♭| A) → B} {k₁ :♭| (x :♭| A) → B}
      (k₂
      :♭| {x₀ :♭| A} {x₁ :♭| A} (x₂ :♭| Id A x₀ x₁) →⁽ᵉ⁾ Id B (k₀ x₀) (k₁ x₁))
      →⁽ᵉ⁾ Id B (q k₀) (Id B .trr (q (a0 ↦ Id B .trl (k₁ (Id A .trr a0)))))
  

  $ narya dtt.ny
  a1 ↦ Id A .trr (f (Id D .trl a1))
    : (x :△| D) → A
  
  a ⤇
  A⁽ᵉᵉ⁾ (ap f (Id D .liftl a.0)) (ap g (Id D .liftl a.1))
  .trr (i (D⁽ᵉᵉ⁾ (Id D .liftl a.0) (Id D .liftl a.1) .trl a.2))
    : {x₀ :△| D} {x₁ :△| D} (x₂ :△| Id D x₀ x₁) →⁽ᵉ⁾ Id A (f x₀) (g x₁)
  
  a ↦ A⁽ᵈᵉ⁾ (ap h (Id A .liftl a)) .trr (d (Id A .trl a))
    : (x :△□| A) →⁽ᵈ⁾ A⁽ᵈ⁾ (h x)
  
  a ⤇
  A⁽ᵈᵉᵉ⁾ (h⁽ᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ a.2 (Id A .liftr a.0) .liftr (refl a.0))))
      (A⁽ᵈᵉᵉ⁾ (h⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.0)))
       .trl.1 (ap d (A⁽ᵉᵉ⁾ .trr.1 (refl a.0))))
      (ap d (A⁽ᵉᵉ⁾ a.2 (Id A .liftr a.0) .trr (refl a.0)))
  .trl (A⁽ᵈᵉ⁾ (ap h (Id A .liftr a.0)) .liftl (d (Id A .trr a.0)))
    : {x₀ :△□| A} {x₁ :△□| A} (x₂ :△□| Id A x₀ x₁)
      →⁽ᵈᵉ⁾ A⁽ᵈᵉ⁾ (ap h x₂)
              (A⁽ᵈᵉ⁾ (ap h (Id A .liftr x₀)) .trl (d (Id A .trr x₀))) (d x₁)
  
  a ⤇
  A⁽ᵈᵉ⁾ (ap k (Id A .liftl a.0)) .trr (kd (A⁽ᵈᵉ⁾ (Id A .liftl a.0) .trl a.1))
    : {𝑥₀ : A} (𝑥₁ : A⁽ᵈ⁾ 𝑥₀) →⁽ᵈ⁾ A⁽ᵈ⁾ (k 𝑥₀)
  
