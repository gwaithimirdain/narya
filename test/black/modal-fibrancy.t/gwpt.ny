option parametric p (rel, Br) ≔ 1 and modal ≔ gwpt

{` The same, in another mode theory. `}

axiom D : Disc

axiom A : Type

def Q : Type ≔ codata [
| x .a : A
| (x :◇| _) .d : D
| (x :◇| _) .k.p : Br D ((x.0 :◇| _) .d) ]

def R : Disc ≔ codata [
| x .d : D
| (x :△| _) .g : A ]

axiom q : Q

axiom qb : Br Q q

axiom r : R

axiom rb : Br R r

echo (refl Q .trr q :◇| _) .d

echo (refl (Br Q q) .trr qb :◇| _) .k

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Disc ≔ D

def v0 : ty0 ≔ Id D .trr ((q :◇| _) .d)

def ck0 : Id ty0 ((refl Q .trr q :◇| _) .d) v0 ≔ refl v0

def ty1 : Disc ≔ Br D ((q :◇| _) .d)

def v1 : ty1 ≔ D⁽ᵖᵉ⁾ ((refl q :◇| _) .d) .trr ((qb :◇| _) .k)

def ck1 : Id ty1 ((refl (Br Q q) .trr qb :◇| _) .k) v1 ≔ refl v1
