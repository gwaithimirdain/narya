option parametric p (rel, Br) ≔ 2 and modal ≔ spatial

{` A modal record type with eta-conversion. `}

def Sh (X :♯| Type) : Type ≔ sig #(transparent) (
  (x :♭| _) .g : X,
  (x :♭| _) .h : Id X ((x :♭| _) .g) ((x :♭| _) .g) )

axiom X : Type

axiom Y : Type

axiom XY : Id Type X Y

axiom s : Sh X

axiom t : Sh X

axiom i : Id (Sh X) s t

axiom b : Br (Sh X) s t

echo refl Sh XY .trr s

echo refl Sh XY .liftr s

echo ((z ↦ refl Sh XY .trr z) : Sh X → Sh Y)

echo refl (Id (Sh X) s t) .trr i

echo refl (Br (Sh X) s t) .trr b

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ Sh Y

def v0 : ty0 ≔ (
  g ≔ XY .trr ((s :♭| _) .g),
  h ≔
    XY⁽ᵉ¹⁾ (XY .liftr ((s :♭| _) .g)) (XY .liftr ((s :♭| _) .g))
      .trr ((s :♭| _) .h))

def ck0 : Id ty0 (refl Sh XY .trr s) v0 ≔ refl v0

def ty1 : Type
  ≔ Sh⁽ᵉ⁾ XY (g ≔ (s :♭| _) .g, h ≔ (s :♭| _) .h)
      (g ≔ XY .trr ((s :♭| _) .g),
       h ≔
         XY⁽ᵉ¹⁾ (XY .liftr ((s :♭| _) .g)) (XY .liftr ((s :♭| _) .g))
           .trr ((s :♭| _) .h))

def v1 : ty1 ≔ (
  g ≔ XY .liftr ((s :♭| _) .g),
  h ≔
    XY⁽ᵉ¹⁾ (XY .liftr ((s :♭| _) .g)) (XY .liftr ((s :♭| _) .g))
      .liftr ((s :♭| _) .h))

def ck1 : Id ty1 (refl Sh XY .liftr s) v1 ≔ refl v1

def ty2 : Type ≔ Sh X → Sh Y

def v2 : ty2 ≔ z ↦ (
  g ≔ XY .trr ((z :♭| _) .g),
  h ≔
    XY⁽ᵉ¹⁾ (XY .liftr ((z :♭| _) .g)) (XY .liftr ((z :♭| _) .g))
      .trr ((z :♭| _) .h))

def ck2 : Id ty2 (((z ↦ refl Sh XY .trr z) : Sh X → Sh Y)) v2 ≔ refl v2

def ty3 : Type
  ≔ Sh⁽ᵉ⁾ (Id X) (g ≔ (s :♭| _) .g, h ≔ (s :♭| _) .h)
      (g ≔ (t :♭| _) .g, h ≔ (t :♭| _) .h)

def v3 : ty3 ≔ (
  g ≔ X⁽ᵉᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g) .trr ((i :♭| _) .g),
  h ≔
    X⁽ᵉᵉᵉ⁾
        (X⁽ᵉᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g)
         .liftr ((i :♭| _) .g))
        (X⁽ᵉᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g)
         .liftr ((i :♭| _) .g)) ((refl s :♭| _) .h) ((refl t :♭| _) .h)
      .trr ((i :♭| _) .h))

def ck3 : Id ty3 (refl (Id (Sh X) s t) .trr i) v3 ≔ refl v3

def ty4 : Type
  ≔ Sh⁽ᵖ⁾ (Br X) (g ≔ (s :♭| _) .g, h ≔ (s :♭| _) .h)
      (g ≔ (t :♭| _) .g, h ≔ (t :♭| _) .h)

def v4 : ty4 ≔ (
  g ≔ X⁽ᵖᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g) .trr ((b :♭| _) .g),
  h ≔
    X⁽ᵉᵖᵉ⁾
        (X⁽ᵖᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g)
         .liftr ((b :♭| _) .g))
        (X⁽ᵖᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g)
         .liftr ((b :♭| _) .g)) ((refl s :♭| _) .h) ((refl t :♭| _) .h)
      .trr ((b :♭| _) .h))

def ck4 : Id ty4 (refl (Br (Sh X) s t) .trr b) v4 ≔ refl v4
