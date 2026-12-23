option parametric p (rel, Br) ≔ 2 and modal ≔ spatial

{` Modal fields, both lower and higher, alongside ordinary ones. `}

axiom A : Type

def S : Type ≔ codata [
| x .a : A
| (x :♭| _) .g : A
| x .r.p : Br A (x.0 .a) (x.1 .a)
| (x :♭| _) .k.p : Br A (x.0 .a) (x.1 .a) ]

axiom s0 : S

axiom s1 : S

axiom s2 : Br S s0 s1

def T : S → S ≔ x ↦ refl S .trr x

echo T s0 .a

echo (T s0 :♭| _) .g

echo rel T s2 .r

echo (rel T s2 :♭| _) .k

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ A

def v0 : ty0 ≔ Id A .trr (s0 .a)

def ck0 : Id ty0 (T s0 .a) v0 ≔ refl v0

def ty1 : Type ≔ A

def v1 : ty1 ≔ Id A .trr ((s0 :♭| _) .g)

def ck1 : Id ty1 ((T s0 :♭| _) .g) v1 ≔ refl v1

def ty2 : Type ≔ Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))

def v2 : ty2
  ≔ A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r)

def ck2 : Id ty2 (rel T s2 .r) v2 ≔ refl v2

def ty3 : Type ≔ Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))

def v3 : ty3
  ≔ A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr ((s2 :♭| _) .k)

def ck3 : Id ty3 ((rel T s2 :♭| _) .k) v3 ≔ refl v3
