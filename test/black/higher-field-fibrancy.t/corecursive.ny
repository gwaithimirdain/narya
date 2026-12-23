option parametric p (rel, Br) ≔ 1

{` Corecursive higher fields, and dependence on other fields and on the self variable. `}

axiom A : Type

axiom B : A → Type

def S : Type ≔ codata [
| x .a : A
| x .b : B (x .a)
| x .n.p : S
| x .d.p : S⁽ᵖ⁾ x.0
| x .g.p : (y : S) → Br B (x.1 .a) (x.0 .b) ]

axiom x : S

axiom b : Br S x

axiom bb : Br (Br S x) b

def T : Br S x → Br S x ≔ b ↦ refl (Br S x) .trr b

echo T b .b

echo T b .n .a

echo T b .d .a

echo T b .d .n .b

echo T b .g x

echo rel T bb .d.1 .n.2 .a

echo rel T bb .d.2 .d.1 .a

echo rel T bb .g.2 (rel x)

{` The computed values are the expected ones, with the expected types: we give them explicitly, so that their types are synthesized independently. `}

def ty0 : Type ≔ Br B (A⁽ᵖᵉ⁾ (refl x .a) .trr (b .a)) (x .b)

def v0 : ty0
  ≔ B⁽ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (refl x .b) .trr (b .b)

def ck0 : Id ty0 (T b .b) v0 ≔ refl v0

def ty1 : Type ≔ A

def v1 : ty1 ≔ Id A .trr (b .n .a)

def ck1 : Id ty1 (T b .n .a) v1 ≔ refl v1

def ty2 : Type ≔ Br A (x .a)

def v2 : ty2 ≔ A⁽ᵖᵉ⁾ (refl x .a) .trr (b .d .a)

def ck2 : Id ty2 (T b .d .a) v2 ≔ refl v2

def ty3 : Type ≔ B (Id A .trr (b .d .n .a))

def v3 : ty3 ≔ Id B (Id A .liftr (b .d .n .a)) .trr (b .d .n .b)

def ck3 : Id ty3 (T b .d .n .b) v3 ≔ refl v3

def ty4 : Type ≔ Br B (A⁽ᵖᵉ⁾ (refl x .a) .trr (b .a)) (x .b)

def v4 : ty4
  ≔ B⁽ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (refl x .b)
      .trr (b .g (S⁽ᵉ⁾ .trl x))

def ck4 : Id ty4 (T b .g x) v4 ≔ refl v4

def ty5 : Type ≔ Br A (rel x .n .a)

def v5 : ty5 ≔ A⁽ᵖᵉ⁾ (x⁽ᵖᵉ⁾ .n.1 .a) .trr (sym (bb .d.1) .n.1 .a)

def ck5 : Id ty5 (rel T bb .d.1 .n.2 .a) v5 ≔ refl v5

def ty6 : Type ≔ A⁽ᵖᵖ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .trr (b .a)) (rel x .d .d .a)

def v6 : ty6
  ≔ A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (x⁽ᵖᵉ⁾ .d.1 .d.1 .a)
      .trr (sym bb .d.1 .d.1 .a)

def ck6 : Id ty6 (rel T bb .d.2 .d.1 .a) v6 ≔ refl v6

def ty7 : Type
  ≔ B⁽ᵖᵖ⁾ (sym (A⁽ᵖᵉᵖ⁾ (x⁽ᵉᵖ⁾ .a) .trr.1 (bb .a)))
      (B⁽ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (refl x .b) .trr (b .b))
      (rel x .g x)

def v7 : ty7
  ≔ B⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉᵖ⁾ (x⁽ᵉᵖ⁾ .a) .liftr.1 (bb .a))⁽³¹²⁾
        (B⁽ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (refl x .b) .liftr (b .b))
        (x⁽ᵖᵉ⁾ .g.1 (S⁽ᵉ⁾ .liftl x))
      .trr (sym bb .g.1 (S⁽ᵖᵉ⁾ (S⁽ᵉ⁾ .liftl x) .trl (rel x)))

def ck7 : Id ty7 (rel T bb .g.2 (rel x)) v7 ≔ refl v7
