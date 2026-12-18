option parametric q (qrel, Qr) ≔ 2

{` Transport along e in a q-instantiation of a glue type. `}
axiom A : Type
axiom B : Type
axiom R : A → B → Type
axiom Re : isBisim A B R
def G ≔ glue A B R Re
axiom a : A
axiom b : B
axiom r : G a b
axiom r1 : G a b
axiom s : Qr (G a b) r r1
axiom a' : A
axiom ea : Id A a a'
axiom r' : G a' b
axiom er : refl ((x : A) ↦ G x b) ea r r'
axiom r1' : G a' b
axiom er1 : refl ((x : A) ↦ G x b) ea r1 r1'
def H ≔ refl ((x : A) ↦ (y z : G x b) ↦ Qr (G x b) y z) ea er er1
echo H .trr s .unglue
echo H .liftr s .unglue
