option parametric p (rel, Br) ≔ 2
and modal ≔ spatial (discrete ≔ p)

def N : Type ≔ data [ zero. | suc. (_ : N) ]

def R : Type ≔ sig ( (x :♭| _) .fst : N, y .snd : N )

axiom r0 : R

axiom r1 : R

axiom r2 : Br R r0 r1
