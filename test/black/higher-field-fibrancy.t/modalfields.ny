option parametric p (rel, Br) ≔ 2
and modal ≔ spatial

{` Fibrancy ignores modal fields, but still computes on the others. `}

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

echo rel T s2 .r

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ A

def v0 : ty0 ≔ Id A .trr (s0 .a)

def ck0 : Id ty0 (T s0 .a) v0 ≔ refl v0

def ty1 : Type ≔ Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))

def v1 : ty1
  ≔ A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r)

def ck1 : Id ty1 (rel T s2 .r) v1 ≔ refl v1
