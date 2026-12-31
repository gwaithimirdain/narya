option parametric p (rel, Br) ≔ 2 and modal ≔ spatial

{` Higher modal fields. `}

axiom A : Type

def S : Type ≔ codata [
| (x :♭| _) .g : A
| (x :♭| _) .k.p : Br A ((x.0 :♭| _) .g) ((x.1 :♭| _) .g)
| (x :♭| _) .j.p : Id (Br A ((x.0 :♭| _) .g) ((x.1 :♭| _) .g)) ((x.2 :♭| _) .k) ((x.2 :♭| _) .k) ]

axiom s0 : S

axiom s1 : S

axiom s2 : Br S s0 s1

axiom t2 : Br S s0 s1

axiom b2 : Br (Br S s0 s1) s2 t2

axiom i0 : Id S s0 s1

axiom i1 : Id S s0 s1

axiom j : Br (Id S s0 s1) i0 i1

def T : S → S ≔ x ↦ refl S .trr x

def Tb : Br S s0 s1 → Br S s0 s1 ≔ x ↦ refl (Br S s0 s1) .trr x

def Lb : (x : Br S s0 s1) → Id (Br S s0 s1) x (Tb x) ≔ x ↦ refl (Br S s0 s1) .liftr x

def Ti : Id S s0 s1 → Id S s0 s1 ≔ x ↦ refl (Id S s0 s1) .trr x

echo (rel T s2 :♭| _) .k

echo (rel T s2 :♭| _) .j

echo (Tb s2 :♭| _) .k

echo (Tb s2 :♭| _) .j

echo (rel Tb b2 :♭| _) .k.1

echo (rel Tb b2 :♭| _) .k.2

echo (rel Lb b2 :♭| _) .k.3

echo (rel Ti j :♭| _) .k.2

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type
  ≔ Br A (Id A .trr ((s0 :♭| _) .g)) (Id A .trr ((s1 :♭| _) .g))

def v0 : ty0
  ≔ A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
      .trr ((s2 :♭| _) .k)

def ck0 : Id ty0 ((rel T s2 :♭| _) .k) v0 ≔ refl v0

def ty1 : Type
  ≔ A⁽ᵖᵉ⁾ (A⁽ᵉᵉ⁾ .trr.1 ((refl s0 :♭| _) .g))
      (A⁽ᵉᵉ⁾ .trr.1 ((refl s1 :♭| _) .g))
      (A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
       .trr ((s2 :♭| _) .k))
      (A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
       .trr ((s2 :♭| _) .k))

def v1 : ty1
  ≔ A⁽ᵖᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ .liftr.1 ((refl s0 :♭| _) .g)))
        (sym (A⁽ᵉᵉ⁾ .liftr.1 ((refl s1 :♭| _) .g)))
        (A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
         .liftr ((s2 :♭| _) .k))
        (A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
         .liftr ((s2 :♭| _) .k))
      .trr ((s2 :♭| _) .j)

def ck1 : Id ty1 ((rel T s2 :♭| _) .j) v1 ≔ refl v1

def ty2 : Type ≔ Br A ((s0 :♭| _) .g) ((s1 :♭| _) .g)

def v2 : ty2
  ≔ A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .k)

def ck2 : Id ty2 ((Tb s2 :♭| _) .k) v2 ≔ refl v2

def ty3 : Type
  ≔ A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .k))
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .k))

def v3 : ty3
  ≔ A⁽ᵖᵉᵉ⁾ ((s0⁽ᵉᵉ⁾ :♭| _) .g) ((s1⁽ᵉᵉ⁾ :♭| _) .g)
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((s2 :♭| _) .k))
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((s2 :♭| _) .k))
      .trr ((s2 :♭| _) .j)

def ck3 : Id ty3 ((Tb s2 :♭| _) .j) v3 ≔ refl v3

def ty4 : Type
  ≔ A⁽ᵖᵖ⁾ ((rel s0 :♭| _) .g) ((rel s1 :♭| _) .g)
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .k))
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((t2 :♭| _) .k))

def v4 : ty4
  ≔ A⁽ᵖᵉᵖ⁾ ((s0⁽ᵉᵖ⁾ :♭| _) .g) ((s1⁽ᵉᵖ⁾ :♭| _) .g) .trr.1 ((b2 :♭| _) .k.1)

def ck4 : Id ty4 ((rel Tb b2 :♭| _) .k.1) v4 ≔ refl v4

def ty5 : Type
  ≔ A⁽ᵖᵖ⁾
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .g))
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((t2 :♭| _) .g))
      ((rel s0 :♭| _) .k) ((rel s1 :♭| _) .k)

def v5 : ty5
  ≔ A⁽ᵖᵖᵉ⁾
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((s2 :♭| _) .g))
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((t2 :♭| _) .g)) ((s0⁽ᵖᵉ⁾ :♭| _) .k.1)
        ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
      .trr ((sym b2 :♭| _) .k.1)

def ck5 : Id ty5 ((rel Tb b2 :♭| _) .k.2) v5 ≔ refl v5

def ty6 : Type
  ≔ A⁽ᵖᵖᵉ⁾
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
       .liftr ((s2 :♭| _) .g))
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
       .liftr ((t2 :♭| _) .g)) ((s0⁽ᵖᵉ⁾ :♭| _) .k.1) ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
      ((sym b2 :♭| _) .k.1)
      (A⁽ᵖᵖᵉ⁾
           (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
            .liftr ((s2 :♭| _) .g))
           (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
            .liftr ((t2 :♭| _) .g)) ((s0⁽ᵖᵉ⁾ :♭| _) .k.1)
           ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
       .trr ((sym b2 :♭| _) .k.1))

def v6 : ty6
  ≔ A⁽ᵖᵖᵉ⁾
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((s2 :♭| _) .g))
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((t2 :♭| _) .g)) ((s0⁽ᵖᵉ⁾ :♭| _) .k.1)
        ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
      .liftr ((sym b2 :♭| _) .k.1)

def ck6 : Id ty6 ((rel Lb b2 :♭| _) .k.3) v6 ≔ refl v6

def ty7 : Type
  ≔ A⁽ᵖᵉ⁾
      (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i0 :♭| _) .g))
      (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i1 :♭| _) .g))
      ((rel s0 :♭| _) .k) ((rel s1 :♭| _) .k)

def v7 : ty7
  ≔ A⁽ᵖᵉᵉ⁾
        (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((i0 :♭| _) .g))
        (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((i1 :♭| _) .g)) ((s0⁽ᵖᵉ⁾ :♭| _) .k.1)
        ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
      .trr ((j⁽²¹⁾ :♭| _) .k.1)

def ck7 : Id ty7 ((rel Ti j :♭| _) .k.2) v7 ≔ refl v7
