option parametric p (rel, Br) ≔ 2

{` Iterated identity and bridge types, in both orders. `}

axiom A : Type

def S : Type ≔ codata [ x .a : A | x .r.p : Br A (x.0 .a) (x.1 .a) ]

axiom x : S

axiom y : S

axiom b0 : Br S x y

axiom b1 : Br S x y

axiom i0 : Id S x y

axiom i1 : Id S x y

axiom q : Id (Br S x y) b0 b1

axiom j : Br (Id S x y) i0 i1

axiom c : Br (Br S x y) b0 b1

def Tq : Id (Br S x y) b0 b1 → Id (Br S x y) b0 b1
  ≔ q ↦ refl (Id (Br S x y) b0 b1) .trr q

def Tj : Br (Id S x y) i0 i1 → Br (Id S x y) i0 i1
  ≔ q ↦ refl (Br (Id S x y) i0 i1) .trr q

def Tc : Br (Br S x y) b0 b1 → Br (Br S x y) b0 b1
  ≔ q ↦ refl (Br (Br S x y) b0 b1) .trr q

def Lc : (q : Br (Br S x y) b0 b1) → Id (Br (Br S x y) b0 b1) q (Tc q)
  ≔ q ↦ refl (Br (Br S x y) b0 b1) .liftr q

echo Tq q .r.1

echo Tj j .r.2

echo Tc c .r.1

echo Tc c .r.2

echo Lc c .r.1

echo Lc c .r.2

{` The computed values are the expected ones, with the expected types: we give them explicitly, so that their types are synthesized independently. `}

def ty0 : Type ≔ A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) (b0 .r) (b1 .r)

def v0 : ty0
  ≔ A⁽ᵖᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1)
      .trr (q .r.1)

def ck0 : Id ty0 (Tq q .r.1) v0 ≔ refl v0

def ty1 : Type ≔ A⁽ᵖᵉ⁾ (i0 .a) (i1 .a) (rel x .r) (rel y .r)

def v1 : ty1
  ≔ A⁽ᵖᵉᵉ⁾ (refl i0 .a) (refl i1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1)
      .trr (j⁽²¹⁾ .r.1)

def ck1 : Id ty1 (Tj j .r.2) v1 ≔ refl v1

def ty2 : Type ≔ A⁽ᵖᵖ⁾ (rel x .a) (rel y .a) (b0 .r) (b1 .r)

def v2 : ty2
  ≔ A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .a) (y⁽ᵖᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1)
      .trr (c .r.1)

def ck2 : Id ty2 (Tc c .r.1) v2 ≔ refl v2

def ty3 : Type ≔ A⁽ᵖᵖ⁾ (b0 .a) (b1 .a) (rel x .r) (rel y .r)

def v3 : ty3
  ≔ A⁽ᵖᵖᵉ⁾ (refl b0 .a) (refl b1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1)
      .trr (sym c .r.1)

def ck3 : Id ty3 (Tc c .r.2) v3 ≔ refl v3

def ty4 : Type
  ≔ A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .a) (y⁽ᵖᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1) (c .r.1)
      (A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .a) (y⁽ᵖᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1)
       .trr (c .r.1))

def v4 : ty4
  ≔ A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .a) (y⁽ᵖᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1)
      .liftr (c .r.1)

def ck4 : Id ty4 (Lc c .r.1) v4 ≔ refl v4

def ty5 : Type
  ≔ A⁽ᵖᵖᵉ⁾ (refl b0 .a) (refl b1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1) (sym c .r.1)
      (A⁽ᵖᵖᵉ⁾ (refl b0 .a) (refl b1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1)
       .trr (sym c .r.1))

def v5 : ty5
  ≔ A⁽ᵖᵖᵉ⁾ (refl b0 .a) (refl b1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1)
      .liftr (sym c .r.1)

def ck5 : Id ty5 (Lc c .r.2) v5 ≔ refl v5
