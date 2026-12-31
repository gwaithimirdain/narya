option parametric p (rel, Br) ≔ 2

{` Higher dimensions. `}

axiom A : Type

def S : Type ≔ codata [
| x .a : A
| x .t.p : Br A (x.0 .a) (x.1 .a)
| x .q.pp : A⁽ᵖᵖ⁾ (x.02 .t) (x.12 .t) (x.20 .t) (x.21 .t) ]

axiom x00 : S

axiom x01 : S

axiom x02 : Br S x00 x01

axiom x10 : S

axiom x11 : S

axiom x12 : Br S x10 x11

axiom x20 : Br S x00 x10

axiom x21 : Br S x01 x11

axiom x22 : S⁽ᵖᵖ⁾ x02 x12 x20 x21

axiom y22 : S⁽ᵖᵖ⁾ x02 x12 x20 x21

axiom z : Br (S⁽ᵖᵖ⁾ x02 x12 x20 x21) x22 y22

echo refl (S⁽ᵖᵖ⁾ x02 x12 x20 x21) .trr x22 .q.12

echo refl (S⁽ᵖᵖ⁾ x02 x12 x20 x21) .trr x22 .t.1

echo refl (Br (S⁽ᵖᵖ⁾ x02 x12 x20 x21) x22 y22) .trr z .q.13

echo refl (Br (S⁽ᵖᵖ⁾ x02 x12 x20 x21) x22 y22) .trr z .q.32

echo refl (Br (S⁽ᵖᵖ⁾ x02 x12 x20 x21) x22 y22) .liftr z .t.3

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ A⁽ᵖᵖ⁾ (x02 .t) (x12 .t) (x20 .t) (x21 .t)

def v0 : ty0
  ≔ A⁽ᵖᵖᵉ⁾ (refl x02 .t.1) (refl x12 .t.1) (refl x20 .t.1) (refl x21 .t.1)
      .trr (x22 .q.12)

def ck0 : Id ty0 (refl (S⁽ᵖᵖ⁾ x02 x12 x20 x21) .trr x22 .q.12) v0 ≔ refl v0

def ty1 : Type ≔ A⁽ᵖᵖ⁾ (x02 .a) (x12 .a) (x20 .t) (x21 .t)

def v1 : ty1
  ≔ A⁽ᵖᵖᵉ⁾ (refl x02 .a) (refl x12 .a) (refl x20 .t.1) (refl x21 .t.1)
      .trr (x22 .t.1)

def ck1 : Id ty1 (refl (S⁽ᵖᵖ⁾ x02 x12 x20 x21) .trr x22 .t.1) v1 ≔ refl v1

def ty2 : Type
  ≔ A⁽ᵖᵖᵖ⁾ (x02⁽ᵖ¹⁾ .t.1) (x12⁽ᵖ¹⁾ .t.1) (x22 .t.1) (y22 .t.1)
      (rel x20 .q.12) (rel x21 .q.12)

def v2 : ty2
  ≔ A⁽ᵖᵖᵖᵉ⁾ (x02⁽ᵖ¹ᵉ⁾ .t.1) (x12⁽ᵖ¹ᵉ⁾ .t.1) (refl x22 .t.1) (refl y22 .t.1)
        (x20⁽ᵖᵉ⁾ .q.12) (x21⁽ᵖᵉ⁾ .q.12)
      .trr (z⁽¹³²⁾ .q.12)

def ck2
  : Id ty2 (refl (Br (S⁽ᵖᵖ⁾ x02 x12 x20 x21) x22 y22) .trr z .q.13) v2
  ≔ refl v2

def ty3 : Type
  ≔ A⁽ᵖᵖᵖ⁾ (sym x22 .t.1) (sym y22 .t.1) (x20⁽ᵖ¹⁾ .t.1) (x21⁽ᵖ¹⁾ .t.1)
      (x02⁽ᵖ¹⁾ .q.12) (x12⁽ᵖ¹⁾ .q.12)

def v3 : ty3
  ≔ A⁽ᵖᵖᵖᵉ⁾ (x22⁽²¹ᵉ⁾ .t.1) (y22⁽²¹ᵉ⁾ .t.1) (x20⁽ᵖ¹ᵉ⁾ .t.1) (x21⁽ᵖ¹ᵉ⁾ .t.1)
        (x02⁽ᵖ¹ᵉ⁾ .q.12) (x12⁽ᵖ¹ᵉ⁾ .q.12)
      .trr (z⁽³²¹⁾ .q.12)

def ck3
  : Id ty3 (refl (Br (S⁽ᵖᵖ⁾ x02 x12 x20 x21) x22 y22) .trr z .q.32) v3
  ≔ refl v3

def ty4 : Type
  ≔ A⁽ᵖᵖᵖᵉ⁾ (refl x22 .a) (refl y22 .a) (x02⁽ᵖ¹ᵉ⁾ .t.1) (x12⁽ᵖ¹ᵉ⁾ .t.1)
      (x20⁽ᵖ¹ᵉ⁾ .t.1) (x21⁽ᵖ¹ᵉ⁾ .t.1) (z⁽³¹²⁾ .t.1)
      (A⁽ᵖᵖᵖᵉ⁾ (refl x22 .a) (refl y22 .a) (x02⁽ᵖ¹ᵉ⁾ .t.1) (x12⁽ᵖ¹ᵉ⁾ .t.1)
           (x20⁽ᵖ¹ᵉ⁾ .t.1) (x21⁽ᵖ¹ᵉ⁾ .t.1)
       .trr (z⁽³¹²⁾ .t.1))

def v4 : ty4
  ≔ A⁽ᵖᵖᵖᵉ⁾ (refl x22 .a) (refl y22 .a) (x02⁽ᵖ¹ᵉ⁾ .t.1) (x12⁽ᵖ¹ᵉ⁾ .t.1)
        (x20⁽ᵖ¹ᵉ⁾ .t.1) (x21⁽ᵖ¹ᵉ⁾ .t.1)
      .liftr (z⁽³¹²⁾ .t.1)

def ck4
  : Id ty4 (refl (Br (S⁽ᵖᵖ⁾ x02 x12 x20 x21) x22 y22) .liftr z .t.3) v4
  ≔ refl v4
