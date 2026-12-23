option parametric p (rel, Br) ≔ 2 and modal ≔ spatial (discrete ≔ p)

{` The modal field disappears in the bridge types, but not in the identity types. `}

axiom A : Type

def S : Type ≔ codata [
| x .a : A
| (x :♭| _) .g : A
| x .r.p : Br A (x.0 .a) (x.1 .a) ]

axiom s0 : S

axiom s1 : S

axiom s2 : Br S s0 s1

axiom t2 : Br S s0 s1

axiom b2 : Br (Br S s0 s1) s2 t2

axiom i2 : Id S s0 s1

axiom j : Id (Br S s0 s1) s2 t2

def T : S → S ≔ x ↦ refl S .trr x

def Tb : Br S s0 s1 → Br S s0 s1 ≔ x ↦ refl (Br S s0 s1) .trr x

echo (T s0 :♭| _) .g

echo (refl (Id S s0 s1) .trr i2 :♭| _) .g

echo Tb s2 .r

echo rel Tb b2 .r.2

echo rel T s2 .r

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ A

def v0 : ty0 ≔ Id A .trr ((s0 :♭| _) .g)

def ck0 : Id ty0 ((T s0 :♭| _) .g) v0 ≔ refl v0

def ty1 : Type ≔ Id A ((s0 :♭| _) .g) ((s1 :♭| _) .g)

def v1 : ty1
  ≔ A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i2 :♭| _) .g)

def ck1 : Id ty1 ((refl (Id S s0 s1) .trr i2 :♭| _) .g) v1 ≔ refl v1

def ty2 : Type ≔ Br A (s0 .a) (s1 .a)

def v2 : ty2 ≔ A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .trr (s2 .r)

def ck2 : Id ty2 (Tb s2 .r) v2 ≔ refl v2

def ty3 : Type
  ≔ A⁽ᵖᵖ⁾ (A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .trr (s2 .a))
      (A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .trr (t2 .a)) (rel s0 .r)
      (rel s1 .r)

def v3 : ty3
  ≔ A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .liftr (s2 .a))
        (A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .liftr (t2 .a)) (s0⁽ᵖᵉ⁾ .r.1)
        (s1⁽ᵖᵉ⁾ .r.1)
      .trr (sym b2 .r.1)

def ck3 : Id ty3 (rel Tb b2 .r.2) v3 ≔ refl v3

def ty4 : Type ≔ Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))

def v4 : ty4
  ≔ A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r)

def ck4 : Id ty4 (rel T s2 .r) v4 ≔ refl v4
