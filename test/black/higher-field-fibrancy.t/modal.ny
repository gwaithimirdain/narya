option parametric p (rel, Br) ≔ 2
and modal ≔ functor

{` A codatatype with a modal parameter. `}

axiom A : DomType

axiom C : (_ :○| A) → CodType

def S (a :○| A) (c : C a) : CodType ≔ codata [
| x .h : C a
| x .r.p : Br C a.2 (x.0 .h) (x.1 .h)
| x .s.p : Id (Br C a.2 (x.0 .h) (x.1 .h)) (x.2 .r) (x.2 .r) ]

axiom a0 : A

axiom a1 : A

axiom a2 : Id A a0 a1

axiom c0 : C a0

axiom c1 : C a1

axiom c2 : Id C a2 c0 c1

axiom s0 : S a0 c0

axiom s1 : S a0 c0

axiom s2 : Br S (rel a0) (rel c0) s0 s1

def T : S a0 c0 → S a1 c1 ≔ x ↦ refl S a2 c2 .trr x

echo T s0 .h

echo rel T s2 .r

echo rel T s2 .s

echo refl (S⁽ᵖ⁾ (rel a0) (rel c0) s0 s1) .trr s2 .r

{` The computed values are the expected ones, with the expected types. `}

def ty0 : CodType ≔ C a1

def v0 : ty0 ≔ Id C a2 .trr (s0 .h)

def ck0 : Id ty0 (T s0 .h) v0 ≔ refl v0

def ty1 : CodType
  ≔ Br C (rel a1) (Id C a2 .trr (s0 .h)) (Id C a2 .trr (s1 .h))

def v1 : ty1
  ≔ C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h))
      .trr (s2 .r)

def ck1 : Id ty1 (rel T s2 .r) v1 ≔ refl v1

def ty2 : CodType
  ≔ C⁽ᵖᵉ⁾ a1⁽ᵖᵉ⁾ (C⁽ᵉᵉ⁾ a2⁽¹ᵉ⁾ .trr.1 (refl s0 .h))
      (C⁽ᵉᵉ⁾ a2⁽¹ᵉ⁾ .trr.1 (refl s1 .h))
      (C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h))
       .trr (s2 .r))
      (C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h))
       .trr (s2 .r))

def v2 : ty2
  ≔ C⁽ᵖᵉᵉ⁾ a2⁽ᵖᵉ¹⁾ (sym (C⁽ᵉᵉ⁾ a2⁽¹ᵉ⁾ .liftr.1 (refl s0 .h)))
        (sym (C⁽ᵉᵉ⁾ a2⁽¹ᵉ⁾ .liftr.1 (refl s1 .h)))
        (C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h))
         .liftr (s2 .r))
        (C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h))
         .liftr (s2 .r))
      .trr (s2 .s)

def ck2 : Id ty2 (rel T s2 .s) v2 ≔ refl v2

def ty3 : CodType ≔ Br C (rel a0) (s0 .h) (s1 .h)

def v3 : ty3 ≔ C⁽ᵖᵉ⁾ a0⁽ᵖᵉ⁾ (refl s0 .h) (refl s1 .h) .trr (s2 .r)

def ck3 : Id ty3 (refl (S⁽ᵖ⁾ (rel a0) (rel c0) s0 s1) .trr s2 .r) v3
  ≔ refl v3
