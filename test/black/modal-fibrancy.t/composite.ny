option parametric p (rel, Br) ≔ 1 and modal ≔ tconn

{` A field annotated by a composite modality. `}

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

echo (refl Q .trr q :△◇| _) .g

echo (refl (Br Q q) .trr qb :△◇| _) .g

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ A

def v0 : ty0 ≔ Id A .trr ((q :△◇| _) .g)

def ck0 : Id ty0 ((refl Q .trr q :△◇| _) .g) v0 ≔ refl v0

def ty1 : Type ≔ Br A ((q :△◇| _) .g)

def v1 : ty1 ≔ A⁽ᵖᵉ⁾ ((refl q :△◇| _) .g) .trr ((qb :△◇| _) .g)

def ck1 : Id ty1 ((refl (Br Q q) .trr qb :△◇| _) .g) v1 ≔ refl v1
