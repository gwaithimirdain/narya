option parametric p (rel, Br) ≔ 2

{` The dimension of a bridge type can overlap with that of a higher field, fully or partially. `}

axiom A : Type

def S : Type ≔ codata [
| x .a : A
| x .t.p : Br A (x.0 .a) (x.1 .a)
| x .q.pp : A⁽ᵖᵖ⁾ (x.02 .t) (x.12 .t) (x.20 .t) (x.21 .t) ]

axiom x : S

axiom y : S

axiom b0 : Br S x y

axiom b1 : Br S x y

axiom bb : Br (Br S x y) b0 b1

def T : Br S x y → Br S x y ≔ b ↦ refl (Br S x y) .trr b

def L : (b : Br S x y) → Id (Br S x y) b (T b)
  ≔ b ↦ refl (Br S x y) .liftr b

def Tl : Br S x y → Br S x y ≔ b ↦ refl (Br S x y) .trl b

echo T b0 .t

echo rel T bb .t.1

echo rel T bb .t.2

echo rel T bb .q.12

echo rel T bb .q.21

echo rel Tl bb .q.12

echo L b0 .t.1

echo rel L bb .q.13

echo rel L bb .q.31

{` The computed values are the expected ones, with the expected types: we give them explicitly, so that their types are synthesized independently. `}

def ty0 : Type ≔ Br A (x .a) (y .a)

def v0 : ty0 ≔ A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t)

def ck0 : Id ty0 (T b0 .t) v0 ≔ refl v0

def ty1 : Type
  ≔ A⁽ᵖᵖ⁾ (rel x .a) (rel y .a)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b1 .t))

def v1 : ty1 ≔ A⁽ᵖᵉᵖ⁾ (x⁽ᵉᵖ⁾ .a) (y⁽ᵉᵖ⁾ .a) .trr.1 (bb .t.1)

def ck1 : Id ty1 (rel T bb .t.1) v1 ≔ refl v1

def ty2 : Type
  ≔ A⁽ᵖᵖ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .a))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b1 .a)) (rel x .t) (rel y .t)

def v2 : ty2
  ≔ A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .a))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .a)) (x⁽ᵖᵉ⁾ .t.1)
        (y⁽ᵖᵉ⁾ .t.1)
      .trr (sym bb .t.1)

def ck2 : Id ty2 (rel T bb .t.2) v2 ≔ refl v2

def ty3 : Type
  ≔ A⁽ᵖᵖ⁾ (rel x .t) (rel y .t)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b1 .t))

def v3 : ty3
  ≔ A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t))
      .trr (bb .q.12)

def ck3 : Id ty3 (rel T bb .q.12) v3 ≔ refl v3

def ty4 : Type
  ≔ A⁽ᵖᵖ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b1 .t)) (rel x .t) (rel y .t)

def v4 : ty4
  ≔ A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (x⁽ᵖᵉ⁾ .t.1)
        (y⁽ᵖᵉ⁾ .t.1)
      .trr (sym bb .q.12)

def ck4 : Id ty4 (rel T bb .q.21) v4 ≔ refl v4

def ty5 : Type
  ≔ A⁽ᵖᵖ⁾ (rel x .t) (rel y .t)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trl (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trl (b1 .t))

def v5 : ty5
  ≔ A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftl (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftl (b1 .t))
      .trl (bb .q.12)

def ck5 : Id ty5 (rel Tl bb .q.12) v5 ≔ refl v5

def ty6 : Type
  ≔ A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) (b0 .t)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t))

def v6 : ty6 ≔ A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t)

def ck6 : Id ty6 (L b0 .t.1) v6 ≔ refl v6

def ty7 : Type
  ≔ A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (bb .q.12)
      (A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
           (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
           (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t))
       .trr (bb .q.12))

def v7 : ty7
  ≔ A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t))
      .liftr (bb .q.12)

def ck7 : Id ty7 (rel L bb .q.13) v7 ≔ refl v7

def ty8 : Type
  ≔ A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (x⁽ᵖᵉ⁾ .t.1)
      (y⁽ᵖᵉ⁾ .t.1) (sym bb .q.12)
      (A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
           (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (x⁽ᵖᵉ⁾ .t.1)
           (y⁽ᵖᵉ⁾ .t.1)
       .trr (sym bb .q.12))

def v8 : ty8
  ≔ A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (x⁽ᵖᵉ⁾ .t.1)
        (y⁽ᵖᵉ⁾ .t.1)
      .liftr (sym bb .q.12)

def ck8 : Id ty8 (rel L bb .q.31) v8 ≔ refl v8
