option parametric q (rel, Br) ≔ 2

{` Transport along e in a q-instantiation of a type at the mode Disc, with a bootstrap generated at startup since the letter of the direction is not the usual one. `}
and modal ≔ tconn

axiom X : Disc

axiom P : X → Disc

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

echo H .liftr u2
