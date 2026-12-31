option parametric p (rel, Br) ≔ 2

{` A codatatype with a parameter, transported along an identification of it. `}

axiom A : Type

axiom B : A → Type

def S (a : A) : Type ≔ codata [
| x .h : B a
| x .r.p : S a.0
| x .f.p : (b : B a.0) → Br B a.2 (x.0 .h) (x.1 .h) ]

axiom a0 : A

axiom a1 : A

axiom a2 : Id A a0 a1

axiom s0 : S a0

axiom s1 : S a0

axiom s2 : Br S (rel a0) s0 s1

def T : S a0 → S a1 ≔ x ↦ refl S a2 .trr x

echo rel T s2 .r

echo rel T s2 .f

echo refl (S⁽ᵖ⁾ (rel a0) s0 s1) .trr s2 .r

echo refl (S⁽ᵖ⁾ (rel a0) s0 s1) .trr s2 .f

{` The computed values are the expected ones, with the expected types: we give them explicitly, so that their types are synthesized independently. `}

def ty0 : Type ≔ S a1

def v0 : ty0 ≔ S⁽ᵉ⁾ a2 .trr (s2 .r)

def ck0 : Id ty0 (rel T s2 .r) v0 ≔ refl v0

def ty1 : Type
  ≔ (b : B a1)
    → Br B (rel a1) (Id B a2 .trr (s0 .h)) (Id B a2 .trr (s1 .h))

def v1 : ty1
  ≔ a1 ↦
    B⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id B a2 .liftr (s0 .h)) (Id B a2 .liftr (s1 .h))
    .trr (s2 .f (Id B a2 .trl a1))

def ck1 : Id ty1 (rel T s2 .f) v1 ≔ refl v1

def ty2 : Type ≔ S a0

def v2 : ty2 ≔ S⁽ᵉ⁾ (refl a0) .trr (s2 .r)

def ck2 : Id ty2 (refl (S⁽ᵖ⁾ (rel a0) s0 s1) .trr s2 .r) v2 ≔ refl v2

def ty3 : Type ≔ (b : B a0) → Br B (rel a0) (s0 .h) (s1 .h)

def v3 : ty3
  ≔ a1 ↦
    B⁽ᵖᵉ⁾ a0⁽ᵖᵉ⁾ (refl s0 .h) (refl s1 .h)
    .trr (s2 .f (Id B (refl a0) .trl a1))

def ck3 : Id ty3 (refl (S⁽ᵖ⁾ (rel a0) s0 s1) .trr s2 .f) v3 ≔ refl v3
