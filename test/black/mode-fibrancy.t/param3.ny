option parametric q (rel, Br) ≔ 3

{` Transport along e in a q-instantiation of a type at the mode Disc, with a bootstrap generated at startup since the arity is greater than 2. `}
and modal ≔ tconn

axiom X : Disc

axiom P : X → Disc

axiom x0 : X

axiom x1 : X

axiom x2 : X

axiom x3 : Br X x0 x1 x2

axiom u0 : P x0

axiom u1 : P x1

axiom u2 : P x2

axiom u3 : rel P x3 u0 u1 u2

axiom x0' : X

axiom e0 : Id X x0 x0'

axiom u0' : P x0'

axiom f0 : refl P e0 u0 u0'

axiom x3' : Br X x0' x1 x2

axiom e3 : refl ((y : X) ↦ Br X y x1 x2) e0 x3 x3'

def H ≔ refl ((y : X) (z : Br X y x1 x2) (v : P y) ↦ rel P z v u1 u2) e0 e3 f0

echo H .trr u3

echo H .liftr u3
