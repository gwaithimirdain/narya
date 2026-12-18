option modal ≔ guarded

{` The precompiled bootstrap for two modes was checked with the names Disc and Type, which here are Type and Timed. `}

axiom X : Timed

axiom x : X

axiom x' : X

axiom e : Id X x x'

def S (z : X) : Timed ≔ sig ( fst : Id X z x, snd : X )

axiom s : S x

echo refl S e .trr s .fst

echo Timed.glue
