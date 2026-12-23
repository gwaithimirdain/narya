option parametric p (rel, Br) ≔ 1 and modal ≔ spatial

{` A corecursive codatatype. `}

def Stream (X :♯| Type) : Type ≔ codata [
| (x :♭| _) .head : X
| (x :♭| _) .tail : Stream X
| (x :♭| _) .c.p : X.1 ((x.0 :♭| _) .head) ]

axiom X : Type

axiom s : Stream X

axiom t : Stream X

axiom b : Br (Stream X) s

axiom i : Id (Stream X) s t

echo ((refl (Stream X) .trr s :♭| _) .tail :♭| _) .head

echo ((refl (Id (Stream X) s t) .trr i :♭| _) .tail :♭| _) .head

echo (refl (Br (Stream X) s) .trr b :♭| _) .c

echo ((refl (Br (Stream X) s) .trr b :♭| _) .tail :♭| _) .c.1

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ X

def v0 : ty0 ≔ Id X .trr (((s :♭| _) .tail :♭| _) .head)

def ck0 : Id ty0 (((refl (Stream X) .trr s :♭| _) .tail :♭| _) .head) v0
  ≔ refl v0

def ty1 : Type
  ≔ Id X (((s :♭| _) .tail :♭| _) .head) (((t :♭| _) .tail :♭| _) .head)

def v1 : ty1
  ≔ X⁽ᵉᵉ⁾ (((refl s :♭| _) .tail :♭| _) .head)
        (((refl t :♭| _) .tail :♭| _) .head)
      .trr (((i :♭| _) .tail :♭| _) .head)

def ck1
  : Id ty1 (((refl (Id (Stream X) s t) .trr i :♭| _) .tail :♭| _) .head) v1
  ≔ refl v1

def ty2 : Type ≔ Br X ((s :♭| _) .head)

def v2 : ty2 ≔ X⁽ᵖᵉ⁾ ((refl s :♭| _) .head) .trr ((b :♭| _) .c)

def ck2 : Id ty2 ((refl (Br (Stream X) s) .trr b :♭| _) .c) v2 ≔ refl v2

def ty3 : Type ≔ Br X (((s :♭| _) .tail :♭| _) .head)

def v3 : ty3
  ≔ X⁽ᵖᵉ⁾ (((refl s :♭| _) .tail :♭| _) .head)
      .trr (((b :♭| _) .tail :♭| _) .c)

def ck3
  : Id ty3 (((refl (Br (Stream X) s) .trr b :♭| _) .tail :♭| _) .c.1) v3
  ≔ refl v3
