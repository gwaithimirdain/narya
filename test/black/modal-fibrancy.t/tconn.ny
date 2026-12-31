option parametric p (rel, Br) ≔ 1 and modal ≔ tconn

{` Modal fields whose types are at a different mode. `}

axiom A : Type

axiom D : Disc

def S (X :△| Disc) : Type ≔ codata [
| (x :◇| _) .g : X
| (x :◇| _) .k.p : X.1 ((x.0 :◇| _) .g) ]

def Q : Type ≔ codata [
| (x :△◇| _) .g : A
| (x :◇| _) .d : D ]

axiom D' : Disc

axiom DD : Id Disc D D'

axiom s : S D

axiom b : Br (S D) s

axiom q : Q

axiom qb : Br Q q

echo (refl S DD .trr s :◇| _) .g

echo (refl (Br (S D) s) .trr b :◇| _) .k

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Disc ≔ D'

def v0 : ty0 ≔ DD .trr ((s :◇| _) .g)

def ck0 : Id ty0 ((refl S DD .trr s :◇| _) .g) v0 ≔ refl v0

def ty1 : Disc ≔ Br D ((s :◇| _) .g)

def v1 : ty1 ≔ D⁽ᵖᵉ⁾ ((refl s :◇| _) .g) .trr ((b :◇| _) .k)

def ck1 : Id ty1 ((refl (Br (S D) s) .trr b :◇| _) .k) v1 ≔ refl v1
