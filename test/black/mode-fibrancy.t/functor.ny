option modal ≔ functor

{` A mode theory with no mode named Type: each mode has its own glue. `}

axiom X : DomType

axiom Y : CodType

axiom x : X

axiom x' : X

axiom e : Id X x x'

axiom y : Y

axiom y' : Y

axiom d : Id Y y y'

def S (z : X) : DomType ≔ sig ( fst : Id X z x, snd : X )

axiom s : S x

echo refl S e .trr s .fst

def T (z : Y) : CodType ≔ sig ( fst : Id Y z y, snd : Y )

axiom t : T y

echo refl T d .trr t .fst

echo DomType.glue

echo CodType.glue
