option dtt

{` Display type theory, where the direction of the higher fields is external. `}

axiom A : Type

def S : Type ≔ codata [
| x .a : A
| x .r.d : A⁽ᵈ⁾ (x.0 .a)
| x .n.d : S⁽ᵈ⁾ x.0 ]

axiom x : S

axiom b : S⁽ᵈ⁾ x

echo refl S .trr x .a

echo refl (S⁽ᵈ⁾ x) .trr b .a

echo refl (S⁽ᵈ⁾ x) .trr b .r

echo refl (S⁽ᵈ⁾ x) .trr b .n .r.1

echo refl (S⁽ᵈ⁾ x) .liftr b .r.1

{` The computed values are the expected ones, with the expected types: we give them explicitly, so that their types are synthesized independently. `}

def ty0 : Type ≔ A

def v0 : ty0 ≔ Id A .trr (x .a)

def ck0 : Id ty0 (refl S .trr x .a) v0 ≔ refl v0

def ty1 : Type ≔ A⁽ᵈ⁾ (x .a)

def v1 : ty1 ≔ A⁽ᵈᵉ⁾ (refl x .a) .trr (b .a)

def ck1 : Id ty1 (refl (S⁽ᵈ⁾ x) .trr b .a) v1 ≔ refl v1

def ty2 : Type ≔ A⁽ᵈ⁾ (x .a)

def v2 : ty2 ≔ A⁽ᵈᵉ⁾ (refl x .a) .trr (b .r)

def ck2 : Id ty2 (refl (S⁽ᵈ⁾ x) .trr b .r) v2 ≔ refl v2

def ty3 : Type ≔ A⁽ᵈ⁾ (x .a)

def v3 : ty3 ≔ A⁽ᵈᵉ⁾ (refl x .a) .trr (b .n .r)

def ck3 : Id ty3 (refl (S⁽ᵈ⁾ x) .trr b .n .r.1) v3 ≔ refl v3

def ty4 : Type ≔ A⁽ᵈᵉ⁾ (refl x .a) (b .r) (A⁽ᵈᵉ⁾ (refl x .a) .trr (b .r))

def v4 : ty4 ≔ A⁽ᵈᵉ⁾ (refl x .a) .liftr (b .r)

def ck4 : Id ty4 (refl (S⁽ᵈ⁾ x) .liftr b .r.1) v4 ≔ refl v4
