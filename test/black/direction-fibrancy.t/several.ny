option parametric q (qrel, Qr) ≔ 2 and parametric r ≔ 1

{` A theory with two added directions, q and r, whose bootstrap is generated at startup with the parts for both of them. `}
axiom A : Type
def P : Type ≔ sig (fst : A, snd : A)
axiom v : P
axiom v' : P
axiom e : Id P v v'
axiom u : P
axiom b : Qr P v u
echo refl ((x : P) ↦ Qr P x u) e .trr b .fst
axiom c : P^^(r) v
echo refl ((x : P) ↦ P^^(r) x) e .trr c .fst
echo refl ((x : P) ↦ P^^(r) x) e .liftr c .snd

{` A mixed instantiation in both directions. `}
axiom w : P^^(r) u
axiom d : Qr (P^^(r)) {v} {u} b c w
axiom b' : Qr P v' u
axiom eb : refl ((x : P) ↦ Qr P x u) e b b'
axiom c' : P^^(r) v'
axiom ec : refl ((x : P) ↦ P^^(r) x) e c c'
echo refl ((x : P) (z : Qr P x u) (y : P^^(r) x) ↦ Qr (P^^(r)) {x} {u} z y w) e eb ec .trr d .fst
