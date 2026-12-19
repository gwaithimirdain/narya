option parametric q (qrel, Qr) ≔ 2 (external) and modal ≔ adjunction (discrete ≔ q)

{` An external direction in a mode theory other than that of display type theory, whose bootstrap is generated at startup in that mode theory. `}
axiom A : Type
def P : Type ≔ sig (fst : A, snd : A)
axiom v : P
axiom v' : P
axiom e : Id P v v'
axiom u : P
axiom b : Qr P v u
echo refl ((x : P) ↦ Qr P x u) e .trr b .fst
