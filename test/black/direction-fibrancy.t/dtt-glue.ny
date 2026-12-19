option dtt

{` Transport along e in a d-instantiation of a glue type, in display type theory. `}
axiom A : Type
axiom B : Type
axiom R : A → B → Type
axiom Re : Type.isBisim A B R
def G ≔ Type.glue A B R Re
axiom b : B
def GxB (x : A) : Type ≔ G x b
axiom a : A
axiom ad : A⁽ᵈ⁾ a
axiom r : G a b
axiom s : GxB⁽ᵈ⁾ ad r
axiom a' : A
axiom ea : Id A a a'
axiom ad' : A⁽ᵈ⁾ a'
axiom ead : refl ((x : A) ↦ A⁽ᵈ⁾ x) ea ad ad'
axiom r' : G a' b
axiom er : refl ((x : A) ↦ G x b) ea r r'
def H ≔ refl ((x : A) (xd : A⁽ᵈ⁾ x) (y : G x b) ↦ GxB⁽ᵈ⁾ xd y) ea ead er
echo H .trr s .unglue
echo H .liftr s .unglue
