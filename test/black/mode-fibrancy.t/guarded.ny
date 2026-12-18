option modal ≔ guarded

{` The bootstrap of this mode theory is not precompiled, so it is generated at startup. `}

axiom X : Timed

axiom x : X

axiom x' : X

axiom e : Id X x x'

def S (z : X) : Timed ≔ sig ( fst : Id X z x, snd : X )

axiom s : S x

echo refl S e .trr s .fst

echo Timed.glue
