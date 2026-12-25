option modal ≔ spatial

{` A modal operator with a modal parameter. `}

def Sh (X :♯| Type) : Type ≔ codata [ (x :♭| _) .g : X ]

axiom X : Type

axiom Y : Type

axiom XY : Id Type X Y

axiom s : Sh X

axiom s' : Sh X

axiom i : Id (Sh X) s s'

echo refl Sh XY .trr s

echo (refl Sh XY .trr s :♭| _) .g

echo (refl Sh XY .liftr s :♭| _) .g

echo ((z ↦ (refl Sh XY .trr z :♭| _) .g) : (z :♭| Sh X) → Y)

echo (refl (Id (Sh X) s s') .trr i :♭| _) .g

def Sh2 (X :♯| Type) : Type ≔ sig ((x :♭| _) .g : X, (x :♭| _) .h : Id X ((x :♭| _) .g) ((x :♭| _) .g))

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ Sh Y

def v0 : ty0 ≔ Sh⁽ᵉ⁾ XY .trr s

def ck0 : Id ty0 (refl Sh XY .trr s) v0 ≔ refl v0

def ty1 : Type ≔ Y

def v1 : ty1 ≔ XY .trr ((s :♭| _) .g)

def ck1 : Id ty1 ((refl Sh XY .trr s :♭| _) .g) v1 ≔ refl v1

def ty2 : Type ≔ XY ((s :♭| _) .g) (XY .trr ((s :♭| _) .g))

def v2 : ty2 ≔ XY .liftr ((s :♭| _) .g)

def ck2 : Id ty2 ((refl Sh XY .liftr s :♭| _) .g) v2 ≔ refl v2

def ty3 : Type ≔ (z :♭| Sh X) → Y

def v3 : ty3 ≔ z ↦ XY .trr ((z :♭| _) .g)

def ck3
  : Id ty3 (((z ↦ (refl Sh XY .trr z :♭| _) .g) : (z :♭| Sh X) → Y)) v3
  ≔ refl v3

def ty4 : Type ≔ Id X ((s :♭| _) .g) ((s' :♭| _) .g)

def v4 : ty4
  ≔ X⁽ᵉᵉ⁾ ((refl s :♭| _) .g) ((refl s' :♭| _) .g) .trr ((i :♭| _) .g)

def ck4 : Id ty4 ((refl (Id (Sh X) s s') .trr i :♭| _) .g) v4 ≔ refl v4
