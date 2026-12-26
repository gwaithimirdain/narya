option parametric p (rel, Br) ≔ 2
and modal ≔ spatial

{` Iterated function types with several modalities, iterated identity and bridge types, and functions with modal functions as arguments. `}

axiom A : Type

axiom B : Type

axiom f : (x :♭| A) (y :♯| B) (z : A) → B

axiom g : (x :♭| A) (y :♯| B) (z : A) → B

axiom i : Id ((x :♭| A) (y :♯| B) (z : A) → B) f g

axiom j : Id ((x :♭| A) (y :♯| B) (z : A) → B) f g

axiom s : Id (Id ((x :♭| A) (y :♯| B) (z : A) → B) f g) i j

axiom b : Br ((x :♭| A) (y :♯| B) (z : A) → B) f g

axiom c : Br ((x :♭| A) (y :♯| B) (z : A) → B) f g

axiom bb : Id (Br ((x :♭| A) (y :♯| B) (z : A) → B) f g) b c

axiom q : (k :♭| (x :♭| A) → B) → B

echo refl ((x :♭| A) (y :♯| B) (z : A) → B) .trr f

echo refl (Id (Id ((x :♭| A) (y :♯| B) (z : A) → B) f g) i j) .trr s

echo refl (Br ((x :♭| A) (y :♯| B) (z : A) → B) f g) .trr b

echo refl (Id (Br ((x :♭| A) (y :♯| B) (z : A) → B) f g) b c) .trr bb

echo refl ((k :♭| (x :♭| A) → B) → B) .trr q

echo refl ((k :♭| (x :♭| A) → B) → B) .liftr q

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ (x :♭| A) (y :♯| B) (z : A) → B

def v0 : ty0
  ≔ a1 a1′ a1″ ↦
    Id B .trr (f (Id A .trl a1) (Id B .trl a1′) (Id A .trl a1″))

def ck0 : Id ty0 (refl ((x :♭| A) (y :♯| B) (z : A) → B) .trr f) v0
  ≔ refl v0

def ty1 : Type
  ≔ {x₀₀ :♭| A} {x₀₁ :♭| A} {x₀₂ :♭| Id A x₀₀ x₀₁} {x₁₀ :♭| A} {x₁₁ :♭| A}
    {x₁₂ :♭| Id A x₁₀ x₁₁} {x₂₀ :♭| Id A x₀₀ x₁₀} {x₂₁ :♭| Id A x₀₁ x₁₁}
    (x₂₂ :♭| A⁽ᵉᵉ⁾ x₀₂ x₁₂ x₂₀ x₂₁) {y₀₀ :♯| B} {y₀₁ :♯| B}
    {y₀₂ :♯| Id B y₀₀ y₀₁} {y₁₀ :♯| B} {y₁₁ :♯| B} {y₁₂ :♯| Id B y₁₀ y₁₁}
    {y₂₀ :♯| Id B y₀₀ y₁₀} {y₂₁ :♯| Id B y₀₁ y₁₁}
    (y₂₂ :♯| B⁽ᵉᵉ⁾ y₀₂ y₁₂ y₂₀ y₂₁) {z₀₀ : A} {z₀₁ : A}
    {z₀₂ : Id A z₀₀ z₀₁} {z₁₀ : A} {z₁₁ : A} {z₁₂ : Id A z₁₀ z₁₁}
    {z₂₀ : Id A z₀₀ z₁₀} {z₂₁ : Id A z₀₁ z₁₁} (z₂₂ : A⁽ᵉᵉ⁾ z₀₂ z₁₂ z₂₀ z₂₁)
    →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f x₀₂ y₀₂ z₀₂) (ap g x₁₂ y₁₂ z₁₂) (i x₂₀ y₂₀ z₂₀)
            (j x₂₁ y₂₁ z₂₁)

def v1 : ty1
  ≔ a a′ a″ ⤇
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
         (B⁽ᵉᵉᵉ⁾
              (B⁽ᵉᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.01) .liftl a′.02)
              (B⁽ᵉᵉ⁾ (Id B .liftl a′.10) (Id B .liftl a′.11) .liftl a′.12)
              (B⁽ᵉᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.10) .liftl a′.20)
              (B⁽ᵉᵉ⁾ (Id B .liftl a′.01) (Id B .liftl a′.11) .liftl a′.21)
          .trl a′.22)
         (A⁽ᵉᵉᵉ⁾
              (A⁽ᵉᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.01) .liftl a″.02)
              (A⁽ᵉᵉ⁾ (Id A .liftl a″.10) (Id A .liftl a″.11) .liftl a″.12)
              (A⁽ᵉᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.10) .liftl a″.20)
              (A⁽ᵉᵉ⁾ (Id A .liftl a″.01) (Id A .liftl a″.11) .liftl a″.21)
          .trl a″.22))

def ck1
  : Id ty1
      (refl (Id (Id ((x :♭| A) (y :♯| B) (z : A) → B) f g) i j) .trr s) v1
  ≔ refl v1

def ty2 : Type
  ≔ {x₀ :♭| A} {x₁ :♭| A} (x₂ :♭| Br A x₀ x₁) {y₀ :♯| B} {y₁ :♯| B}
    (y₂ :♯| Br B y₀ y₁) {z₀ : A} {z₁ : A} (z₂ : Br A z₀ z₁)
    →⁽ᵖ⁾ Br B (f x₀ y₀ z₀) (g x₁ y₁ z₁)

def v2 : ty2
  ≔ a a′ a″ ⤇
    B⁽ᵖᵉ⁾ (ap f (Id A .liftl a.0) (Id B .liftl a′.0) (Id A .liftl a″.0))
        (ap g (Id A .liftl a.1) (Id B .liftl a′.1) (Id A .liftl a″.1))
    .trr
      (b (A⁽ᵖᵉ⁾ (Id A .liftl a.0) (Id A .liftl a.1) .trl a.2)
         (B⁽ᵖᵉ⁾ (Id B .liftl a′.0) (Id B .liftl a′.1) .trl a′.2)
         (A⁽ᵖᵉ⁾ (Id A .liftl a″.0) (Id A .liftl a″.1) .trl a″.2))

def ck2
  : Id ty2 (refl (Br ((x :♭| A) (y :♯| B) (z : A) → B) f g) .trr b) v2
  ≔ refl v2

def ty3 : Type
  ≔ {x₀₀ :♭| A} {x₀₁ :♭| A} {x₀₂ :♭| Id A x₀₀ x₀₁} {x₁₀ :♭| A} {x₁₁ :♭| A}
    {x₁₂ :♭| Id A x₁₀ x₁₁} {x₂₀ :♭| Br A x₀₀ x₁₀} {x₂₁ :♭| Br A x₀₁ x₁₁}
    (x₂₂ :♭| A⁽ᵖᵉ⁾ x₀₂ x₁₂ x₂₀ x₂₁) {y₀₀ :♯| B} {y₀₁ :♯| B}
    {y₀₂ :♯| Id B y₀₀ y₀₁} {y₁₀ :♯| B} {y₁₁ :♯| B} {y₁₂ :♯| Id B y₁₀ y₁₁}
    {y₂₀ :♯| Br B y₀₀ y₁₀} {y₂₁ :♯| Br B y₀₁ y₁₁}
    (y₂₂ :♯| B⁽ᵖᵉ⁾ y₀₂ y₁₂ y₂₀ y₂₁) {z₀₀ : A} {z₀₁ : A}
    {z₀₂ : Id A z₀₀ z₀₁} {z₁₀ : A} {z₁₁ : A} {z₁₂ : Id A z₁₀ z₁₁}
    {z₂₀ : Br A z₀₀ z₁₀} {z₂₁ : Br A z₀₁ z₁₁} (z₂₂ : A⁽ᵖᵉ⁾ z₀₂ z₁₂ z₂₀ z₂₁)
    →⁽ᵖᵉ⁾ B⁽ᵖᵉ⁾ (ap f x₀₂ y₀₂ z₀₂) (ap g x₁₂ y₁₂ z₁₂) (b x₂₀ y₂₀ z₂₀)
            (c x₂₁ y₂₁ z₂₁)

def v3 : ty3
  ≔ a a′ a″ ⤇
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
         (B⁽ᵖᵉᵉ⁾
              (B⁽ᵉᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.01) .liftl a′.02)
              (B⁽ᵉᵉ⁾ (Id B .liftl a′.10) (Id B .liftl a′.11) .liftl a′.12)
              (B⁽ᵖᵉ⁾ (Id B .liftl a′.00) (Id B .liftl a′.10) .liftl a′.20)
              (B⁽ᵖᵉ⁾ (Id B .liftl a′.01) (Id B .liftl a′.11) .liftl a′.21)
          .trl a′.22)
         (A⁽ᵖᵉᵉ⁾
              (A⁽ᵉᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.01) .liftl a″.02)
              (A⁽ᵉᵉ⁾ (Id A .liftl a″.10) (Id A .liftl a″.11) .liftl a″.12)
              (A⁽ᵖᵉ⁾ (Id A .liftl a″.00) (Id A .liftl a″.10) .liftl a″.20)
              (A⁽ᵖᵉ⁾ (Id A .liftl a″.01) (Id A .liftl a″.11) .liftl a″.21)
          .trl a″.22))

def ck3
  : Id ty3
      (refl (Id (Br ((x :♭| A) (y :♯| B) (z : A) → B) f g) b c) .trr bb) v3
  ≔ refl v3

def ty4 : Type ≔ (k :♭| (x :♭| A) → B) → B

def v4 : ty4 ≔ a1 ↦ Id B .trr (q (a0 ↦ Id B .trl (a1 (Id A .trr a0))))

def ck4 : Id ty4 (refl ((k :♭| (x :♭| A) → B) → B) .trr q) v4 ≔ refl v4

def ty5 : Type
  ≔ {k₀ :♭| (x :♭| A) → B} {k₁ :♭| (x :♭| A) → B}
    (k₂
    :♭| {x₀ :♭| A} {x₁ :♭| A} (x₂ :♭| Id A x₀ x₁) →⁽ᵉ⁾ Id B (k₀ x₀) (k₁ x₁))
    →⁽ᵉ⁾ Id B (q k₀) (Id B .trr (q (a0 ↦ Id B .trl (k₁ (Id A .trr a0)))))

def v5 : ty5
  ≔ a ⤇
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
              (ap a.1
                 (A⁽ᵉᵉ⁾ (Id A .liftr a′.0) (Id A .liftr a′.1) .trr a′.2))))
        (B⁽ᵉᵉ⁾ .trr.1
           (ap q {a0 ↦ Id B .trl (a.1 (Id A .trr a0))}
              {a0 ↦ Id B .trl (a.1 (Id A .trr a0))}
              (a0 ⤇ B⁽ᵉᵉ⁾ .trl.1 (ap a.1 (A⁽ᵉᵉ⁾ .trr.1 a0.2)))))
    .trl (Id B .liftr (q (a0 ↦ Id B .trl (a.1 (Id A .trr a0)))))

def ck5 : Id ty5 (refl ((k :♭| (x :♭| A) → B) → B) .liftr q) v5 ≔ refl v5
