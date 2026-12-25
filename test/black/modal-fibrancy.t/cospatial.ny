option modal ≔ cospatial

{` A modal field and an ordinary one that depend on a parameter. `}

axiom A : Type

axiom B : A → Type

def S (y : A) : Type ≔ codata [
| x .a : B y
| (x :ʃ| _) .g : A
| (x :ʃ| _) .h : B ((x :ʃ| _) .g) ]

axiom y0 : A

axiom y1 : A

axiom y2 : Id A y0 y1

axiom s0 : S y0

axiom s1 : S y0

axiom i : Id (S y0) s0 s1

echo refl S y2 .trr s0 .a

echo (refl S y2 .trr s0 :ʃ| _) .g

echo (refl S y2 .liftr s0 :ʃ| _) .h

echo (refl (Id (S y0) s0 s1) .trr i :ʃ| _) .h

echo ((z ↦ (refl S y2 .trr z :ʃ| _) .h) : (z :ʃ| S y0) → B (Id A .trr ((z :ʃ| _) .g)))

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ B y1

def v0 : ty0 ≔ Id B y2 .trr (s0 .a)

def ck0 : Id ty0 (refl S y2 .trr s0 .a) v0 ≔ refl v0

def ty1 : Type ≔ A

def v1 : ty1 ≔ Id A .trr ((s0 :ʃ| _) .g)

def ck1 : Id ty1 ((refl S y2 .trr s0 :ʃ| _) .g) v1 ≔ refl v1

def ty2 : Type
  ≔ Id B (Id A .liftr ((s0 :ʃ| _) .g)) ((s0 :ʃ| _) .h)
      (Id B (Id A .liftr ((s0 :ʃ| _) .g)) .trr ((s0 :ʃ| _) .h))

def v2 : ty2 ≔ Id B (Id A .liftr ((s0 :ʃ| _) .g)) .liftr ((s0 :ʃ| _) .h)

def ck2 : Id ty2 ((refl S y2 .liftr s0 :ʃ| _) .h) v2 ≔ refl v2

def ty3 : Type
  ≔ Id B
      (A⁽ᵉᵉ⁾ ((refl s0 :ʃ| _) .g) ((refl s1 :ʃ| _) .g) .trr ((i :ʃ| _) .g))
      ((s0 :ʃ| _) .h) ((s1 :ʃ| _) .h)

def v3 : ty3
  ≔ B⁽ᵉᵉ⁾
        (A⁽ᵉᵉ⁾ ((refl s0 :ʃ| _) .g) ((refl s1 :ʃ| _) .g)
         .liftr ((i :ʃ| _) .g)) ((refl s0 :ʃ| _) .h) ((refl s1 :ʃ| _) .h)
      .trr ((i :ʃ| _) .h)

def ck3 : Id ty3 ((refl (Id (S y0) s0 s1) .trr i :ʃ| _) .h) v3 ≔ refl v3

def ty4 : Type ≔ (z :ʃ| S y0) → B (Id A .trr ((z :ʃ| _) .g))

def v4 : ty4 ≔ z ↦ Id B (Id A .liftr ((z :ʃ| _) .g)) .trr ((z :ʃ| _) .h)

def ck4
  : Id ty4
      (((z ↦ (refl S y2 .trr z :ʃ| _) .h)
        : (z :ʃ| S y0) → B (Id A .trr ((z :ʃ| _) .g)))) v4
  ≔ refl v4
