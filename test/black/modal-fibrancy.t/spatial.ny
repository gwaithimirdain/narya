option parametric p (rel, Br) ≔ 2 and modal ≔ spatial

{` A dependent modal field, along with a nonmodal one. `}

axiom A : Type

axiom B : A → Type

def S : Type ≔ codata [
| x .a : A
| (x :♭| _) .g : A
| (x :♭| _) .h : B ((x :♭| _) .g) ]

axiom s0 : S

axiom s1 : S

axiom s2 : Br S s0 s1

axiom t2 : Br S s0 s1

axiom i2 : Id S s0 s1

axiom b2 : Br (Br S s0 s1) s2 t2

def T : S → S ≔ x ↦ refl S .trr x

def L : (x : S) → Id S x (T x) ≔ x ↦ refl S .liftr x

def Tl : S → S ≔ x ↦ refl S .trl x

def Ti : Id S s0 s1 → Id S s0 s1 ≔ x ↦ refl (Id S s0 s1) .trr x

def Tb : Br S s0 s1 → Br S s0 s1 ≔ x ↦ refl (Br S s0 s1) .trr x

echo (T s0 :♭| _) .g

echo (T s0 :♭| _) .h

echo (L s0 :♭| _) .h

echo (Tl s0 :♭| _) .h

echo (Ti i2 :♭| _) .g

echo (Ti i2 :♭| _) .h

echo (Tb s2 :♭| _) .h

echo (rel Tb b2 :♭| _) .h

echo (rel T s2 :♭| _) .h

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ A

def v0 : ty0 ≔ Id A .trr ((s0 :♭| _) .g)

def ck0 : Id ty0 ((T s0 :♭| _) .g) v0 ≔ refl v0

def ty1 : Type ≔ B (Id A .trr ((s0 :♭| _) .g))

def v1 : ty1 ≔ Id B (Id A .liftr ((s0 :♭| _) .g)) .trr ((s0 :♭| _) .h)

def ck1 : Id ty1 ((T s0 :♭| _) .h) v1 ≔ refl v1

def ty2 : Type
  ≔ Id B (Id A .liftr ((s0 :♭| _) .g)) ((s0 :♭| _) .h)
      (Id B (Id A .liftr ((s0 :♭| _) .g)) .trr ((s0 :♭| _) .h))

def v2 : ty2 ≔ Id B (Id A .liftr ((s0 :♭| _) .g)) .liftr ((s0 :♭| _) .h)

def ck2 : Id ty2 ((L s0 :♭| _) .h) v2 ≔ refl v2

def ty3 : Type ≔ B (Id A .trl ((s0 :♭| _) .g))

def v3 : ty3 ≔ Id B (Id A .liftl ((s0 :♭| _) .g)) .trl ((s0 :♭| _) .h)

def ck3 : Id ty3 ((Tl s0 :♭| _) .h) v3 ≔ refl v3

def ty4 : Type ≔ Id A ((s0 :♭| _) .g) ((s1 :♭| _) .g)

def v4 : ty4
  ≔ A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i2 :♭| _) .g)

def ck4 : Id ty4 ((Ti i2 :♭| _) .g) v4 ≔ refl v4

def ty5 : Type
  ≔ Id B
      (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i2 :♭| _) .g))
      ((s0 :♭| _) .h) ((s1 :♭| _) .h)

def v5 : ty5
  ≔ B⁽ᵉᵉ⁾
        (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((i2 :♭| _) .g)) ((refl s0 :♭| _) .h) ((refl s1 :♭| _) .h)
      .trr ((i2 :♭| _) .h)

def ck5 : Id ty5 ((Ti i2 :♭| _) .h) v5 ≔ refl v5

def ty6 : Type
  ≔ Br B
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .g))
      ((s0 :♭| _) .h) ((s1 :♭| _) .h)

def v6 : ty6
  ≔ B⁽ᵖᵉ⁾
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((s2 :♭| _) .g)) ((refl s0 :♭| _) .h) ((refl s1 :♭| _) .h)
      .trr ((s2 :♭| _) .h)

def ck6 : Id ty6 ((Tb s2 :♭| _) .h) v6 ≔ refl v6

def ty7 : Type
  ≔ B⁽ᵖᵖ⁾
      (A⁽ᵖᵉᵖ⁾ ((s0⁽ᵉᵖ⁾ :♭| _) .g) ((s1⁽ᵉᵖ⁾ :♭| _) .g)
       .trr.1 ((b2 :♭| _) .g)) ((rel s0 :♭| _) .h) ((rel s1 :♭| _) .h)
      (B⁽ᵖᵉ⁾
           (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
            .liftr ((s2 :♭| _) .g)) ((refl s0 :♭| _) .h)
           ((refl s1 :♭| _) .h)
       .trr ((s2 :♭| _) .h))
      (B⁽ᵖᵉ⁾
           (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
            .liftr ((t2 :♭| _) .g)) ((refl s0 :♭| _) .h)
           ((refl s1 :♭| _) .h)
       .trr ((t2 :♭| _) .h))

def v7 : ty7
  ≔ B⁽ᵖᵉᵖ⁾
        (A⁽ᵖᵉᵖ⁾ ((s0⁽ᵉᵖ⁾ :♭| _) .g) ((s1⁽ᵉᵖ⁾ :♭| _) .g)
         .liftr.1 ((b2 :♭| _) .g)) ((s0⁽ᵉᵖ⁾ :♭| _) .h) ((s1⁽ᵉᵖ⁾ :♭| _) .h)
      .trr.1 ((b2 :♭| _) .h)

def ck7 : Id ty7 ((rel Tb b2 :♭| _) .h) v7 ≔ refl v7

def ty8 : Type
  ≔ Br B (A⁽ᵉᵖ⁾ .trr.1 ((s2 :♭| _) .g))
      (Id B (Id A .liftr ((s0 :♭| _) .g)) .trr ((s0 :♭| _) .h))
      (Id B (Id A .liftr ((s1 :♭| _) .g)) .trr ((s1 :♭| _) .h))

def v8 : ty8
  ≔ B⁽ᵉᵖ⁾ (A⁽ᵉᵖ⁾ .liftr.1 ((s2 :♭| _) .g)) .trr.1 ((s2 :♭| _) .h)

def ck8 : Id ty8 ((rel T s2 :♭| _) .h) v8 ≔ refl v8
