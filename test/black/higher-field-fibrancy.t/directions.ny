option parametric p (rel, Br) ≔ 2
and parametric q (srel, Un) ≔ 1

{` Higher fields in two directions of different arities, and a mixed one. `}

axiom A : Type

def S : Type ≔ codata [
| x .a : A
| x .r.p : Br A (x.0 .a) (x.1 .a)
| x .s.q : Un A (x.0 .a)
| x .m.pq : A⁽ᵖ𐞥⁾ (x.01 .s) (x.11 .s) (x.20 .r) ]

axiom x : S

axiom y : S

axiom b : Br S x y

axiom u : Un S x

axiom xq : Un S x

axiom yq : Un S y

axiom bq : S⁽ᵖ𐞥⁾ (srel x) (srel y) b

echo refl (Br S x y) .trr b .r

echo refl (Un S x) .trr u .s

def Tp : Br S x y → Br S x y ≔ b ↦ refl (Br S x y) .trr b

def Tu : Un S x → Un S x ≔ b ↦ refl (Un S x) .trr b

echo srel Tp bq .r.1

echo srel Tp bq .s.2

echo srel Tp bq .m.12

{` The computed values are the expected ones, with the expected types: we give them explicitly, so that their types are synthesized independently. `}

def ty0 : Type ≔ Br A (x .a) (y .a)

def v0 : ty0 ≔ A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b .r)

def ck0 : Id ty0 (refl (Br S x y) .trr b .r) v0 ≔ refl v0

def ty1 : Type ≔ Un A (x .a)

def v1 : ty1 ≔ A⁽𐞥ᵉ⁾ (refl x .a) .trr (u .s)

def ck1 : Id ty1 (refl (Un S x) .trr u .s) v1 ≔ refl v1

def ty2 : Type
  ≔ A⁽ᵖ𐞥⁾ (srel x .a) (srel y .a)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b .r))

def v2 : ty2 ≔ A⁽ᵖᵉ𐞥⁾ (x⁽ᵉ𐞥⁾ .a) (y⁽ᵉ𐞥⁾ .a) .trr.1 (bq .r.1)

def ck2 : Id ty2 (srel Tp bq .r.1) v2 ≔ refl v2

def ty3 : Type
  ≔ A⁽𐞥ᵖ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b .a)) (srel x .s)
      (srel y .s)

def v3 : ty3
  ≔ A⁽𐞥ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b .a)) (x⁽𐞥ᵉ⁾ .s.1)
        (y⁽𐞥ᵉ⁾ .s.1)
      .trr (bq⁽²¹⁾ .s.1)

def ck3 : Id ty3 (srel Tp bq .s.2) v3 ≔ refl v3

def ty4 : Type
  ≔ A⁽ᵖ𐞥⁾ (srel x .s) (srel y .s)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b .r))

def v4 : ty4
  ≔ A⁽ᵖ𐞥ᵉ⁾ (x⁽𐞥ᵉ⁾ .s.1) (y⁽𐞥ᵉ⁾ .s.1)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b .r))
      .trr (bq .m.12)

def ck4 : Id ty4 (srel Tp bq .m.12) v4 ≔ refl v4
