option modal ≔ tconn (modes ≔ Crisp U)

{` The constants of the bootstrap at a mode follow its renaming. `}
axiom X : Crisp
axiom R : X → X → Crisp
axiom Re : Crisp.isBisim X X R
def G ≔ Crisp.glue X X R Re
axiom x : X
axiom x' : X
axiom e : Id X x x'
axiom g : G x x
echo refl ((y : X) ↦ G y x) e .trr g
echo Crisp.glue
echo U.glue
