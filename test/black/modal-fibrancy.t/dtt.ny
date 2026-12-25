option dtt

{` Modal fields between two modes. `}

axiom A : Type

axiom D : Disc

def S : Type ≔ codata [
| x .a : A
| (x :◇| _) .g : D ]

def R : Disc ≔ codata [
| x .d : D
| (x :△| _) .g : A ]

def Q : Type ≔ codata [
| x .a : A
| (x :△◇| _) .g : A
| x .r.d : A⁽ᵈ⁾ (x.0 .a) ]

axiom s0 : S

axiom i : Id S s0 s0

axiom sd : S⁽ᵈ⁾ s0

axiom r0 : R

axiom r1 : R

axiom ri : Id R r0 r1

axiom q0 : Q

axiom qd : Q⁽ᵈ⁾ q0

echo (refl R .trr r0 :△| _) .g

echo (refl (Id R r0 r1) .trr ri :△| _) .g

echo refl (S⁽ᵈ⁾ s0) .trr sd .a

echo refl (Q⁽ᵈ⁾ q0) .trr qd .r

echo (refl Q .trr q0 :△◇| _) .g

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ A

def v0 : ty0 ≔ Id A .trr ((r0 :△| _) .g)

def ck0 : Id ty0 ((refl R .trr r0 :△| _) .g) v0 ≔ refl v0

def ty1 : Type ≔ Id A ((r0 :△| _) .g) ((r1 :△| _) .g)

def v1 : ty1
  ≔ A⁽ᵉᵉ⁾ ((refl r0 :△| _) .g) ((refl r1 :△| _) .g) .trr ((ri :△| _) .g)

def ck1 : Id ty1 ((refl (Id R r0 r1) .trr ri :△| _) .g) v1 ≔ refl v1

def ty2 : Type ≔ A⁽ᵈ⁾ (s0 .a)

def v2 : ty2 ≔ A⁽ᵈᵉ⁾ (refl s0 .a) .trr (sd .a)

def ck2 : Id ty2 (refl (S⁽ᵈ⁾ s0) .trr sd .a) v2 ≔ refl v2

def ty3 : Type ≔ A⁽ᵈ⁾ (q0 .a)

def v3 : ty3 ≔ A⁽ᵈᵉ⁾ (refl q0 .a) .trr (qd .r)

def ck3 : Id ty3 (refl (Q⁽ᵈ⁾ q0) .trr qd .r) v3 ≔ refl v3

def ty4 : Type ≔ A

def v4 : ty4 ≔ Id A .trr ((q0 :△◇| _) .g)

def ck4 : Id ty4 ((refl Q .trr q0 :△◇| _) .g) v4 ≔ refl v4
