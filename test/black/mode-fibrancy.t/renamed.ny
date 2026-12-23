option modal ≔ tconn (modes ≔ Crisp U)

{` The constants of the bootstrap at a mode follow its renaming. `}
axiom X : Crisp
axiom R : X → X → Crisp
axiom trr : X → X
axiom liftr : (x : X) → R x (trr x)
axiom utrr : (x y : X) (r : R x y) → Id X y (trr x)
axiom uliftr : (x y : X) (r : R x y) → Id (R x) (utrr x y r) r (liftr x)
axiom trl : X → X
axiom liftl : (y : X) → R (trl y) y
axiom utrl : (x y : X) (r : R x y) → Id X x (trl y)
axiom uliftl : (x y : X) (r : R x y) → Id R (utrl x y r) (refl y) r (liftl y)
def G ≔ Crisp.glue X X R trr liftr utrr uliftr trl liftl utrl uliftl
axiom x : X
axiom x' : X
axiom e : Id X x x'
axiom g : G x x
echo refl ((y : X) ↦ G y x) e .trr g
echo Crisp.glue
echo U.glue
