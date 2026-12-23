option parametric p (rel, Br) ≔ 0 and modal ≔ spatial

{` Arity zero. `}

axiom X : Type

def S : Type ≔ codata [
| (x :♭| _) .g : X
| (x :♭| _) .c.p : Br X . ]

axiom b : Br S .

axiom c : Br (Br S .) .

echo (refl (Br S .) .trr b :♭| _) .c

echo (refl (Br S .) .trr b :♭| _) .g

echo (refl (Br (Br S .) .) .trr c :♭| _) .c.1

echo (refl (Br (Br S .) .) .liftr c :♭| _) .c.2

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ Br X .

def v0 : ty0 ≔ X⁽ᵖᵉ⁾ . .trr ((b :♭| _) .c)

def ck0 : Id ty0 ((refl (Br S .) .trr b :♭| _) .c) v0 ≔ refl v0

def ty1 : Type ≔ Br X .

def v1 : ty1 ≔ X⁽ᵖᵉ⁾ . .trr ((b :♭| _) .g)

def ck1 : Id ty1 ((refl (Br S .) .trr b :♭| _) .g) v1 ≔ refl v1

def ty2 : Type ≔ X⁽ᵖᵖ⁾ . .

def v2 : ty2 ≔ X⁽ᵖᵖᵉ⁾ . . .trr ((c :♭| _) .c.1)

def ck2 : Id ty2 ((refl (Br (Br S .) .) .trr c :♭| _) .c.1) v2 ≔ refl v2

def ty3 : Type
  ≔ X⁽ᵖᵖᵉ⁾ . . ((sym c :♭| _) .c.1) (X⁽ᵖᵖᵉ⁾ . . .trr ((sym c :♭| _) .c.1))

def v3 : ty3 ≔ X⁽ᵖᵖᵉ⁾ . . .liftr ((sym c :♭| _) .c.1)

def ck3 : Id ty3 ((refl (Br (Br S .) .) .liftr c :♭| _) .c.2) v3 ≔ refl v3
