option modal ≔ tconn

{` Transport along e in the mode Disc, as well as in Type. `}
def trD (A : Disc) (x x' y : A) (e : Id A x x') (r : Id A x y) : Id A x' y
  ≔ refl ((z : A) ↦ Id A z y) e .trr r
def trT (A : Type) (x x' y : A) (e : Id A x x') (r : Id A x y) : Id A x' y
  ≔ refl ((z : A) ↦ Id A z y) e .trr r
axiom X : Disc
axiom P : X → Disc
axiom Q : X → Disc
axiom x : X
axiom x' : X
axiom e : Id X x x'
def S (y : X) : Disc ≔ sig (fst : Id X y x, snd : Q y)
axiom s : S x
echo refl S e .trr s .fst
echo refl S e .liftr s .fst
echo refl ((y : X) ↦ P y → Q y) e .trr

{` Glue types at each mode, including Type, are prefixed by its name. `}
axiom R : X → X → Disc
axiom Re : Disc.isBisim X X R
def G ≔ Disc.glue X X R Re
axiom g : G x x
echo refl ((y : X) ↦ G y x) e .trr g
echo Disc.glue
echo Type.glue
