option parametric p (rel, Br) ≔ 0

{` Arity zero. `}

axiom A : Type

def S : Type ≔ codata [ x .a : A | x .r.p : Br A . | x .m.pp : A⁽ᵖᵖ⁾ . . ]

axiom b : Br S .

axiom c : S⁽ᵖᵖ⁾ . .

def T : S⁽ᵖᵖ⁾ . . → S⁽ᵖᵖ⁾ . . ≔ c ↦ refl (S⁽ᵖᵖ⁾ . .) .trr c

echo refl (Br S .) .trr b .r

echo T c .r.1

echo T c .r.2

echo T c .m.12

echo refl (S⁽ᵖᵖ⁾ . .) .liftl c .m.21

{` The computed values are the expected ones, with the expected types: we give them explicitly, so that their types are synthesized independently. `}

def ty0 : Type ≔ Br A .

def v0 : ty0 ≔ A⁽ᵖᵉ⁾ . .trr (b .r)

def ck0 : Id ty0 (refl (Br S .) .trr b .r) v0 ≔ refl v0

def ty1 : Type ≔ A⁽ᵖᵖ⁾ . .

def v1 : ty1 ≔ A⁽ᵖᵖᵉ⁾ . . .trr (c .r.1)

def ck1 : Id ty1 (T c .r.1) v1 ≔ refl v1

def ty2 : Type ≔ A⁽ᵖᵖ⁾ . .

def v2 : ty2 ≔ A⁽ᵖᵖᵉ⁾ . . .trr (sym c .r.1)

def ck2 : Id ty2 (T c .r.2) v2 ≔ refl v2

def ty3 : Type ≔ A⁽ᵖᵖ⁾ . .

def v3 : ty3 ≔ A⁽ᵖᵖᵉ⁾ . . .trr (c .m.12)

def ck3 : Id ty3 (T c .m.12) v3 ≔ refl v3

def ty4 : Type ≔ A⁽ᵖᵖᵉ⁾ . . (A⁽ᵖᵖᵉ⁾ . . .trl (sym c .m.12)) (sym c .m.12)

def v4 : ty4 ≔ A⁽ᵖᵖᵉ⁾ . . .liftl (sym c .m.12)

def ck4 : Id ty4 (refl (S⁽ᵖᵖ⁾ . .) .liftl c .m.21) v4 ≔ refl v4
