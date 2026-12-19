option parametric p (rel, Br) ≔ 2

{` A precompiled bootstrap with a direction, for two modes of which the first is discrete, checked with the names Disc and Type. `}
and modal ≔ functor (discrete ≔ p)

axiom X : CodType

axiom P : X → CodType

axiom x0 : X

axiom x1 : X

axiom x2 : Br X x0 x1

axiom u0 : P x0

axiom u1 : P x1

axiom u2 : rel P x2 u0 u1

axiom x0' : X

axiom e0 : Id X x0 x0'

axiom u0' : P x0'

axiom f0 : refl P e0 u0 u0'

axiom x2' : Br X x0' x1

axiom e2 : refl ((y : X) ↦ Br X y x1) e0 x2 x2'

def H ≔ refl ((y : X) (z : Br X y x1) (v : P y) ↦ rel P z v u1) e0 e2 f0

echo H .trr u2

axiom D : DomType

axiom d : D

axiom d' : D

axiom ed : Id D d d'

def S (z : D) : DomType ≔ sig ( fst : Id D z d, snd : D )

axiom s : S d

echo refl S ed .trr s .fst

echo DomType.isBisim

echo CodType.isBisim
