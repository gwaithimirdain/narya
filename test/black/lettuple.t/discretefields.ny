def N : Type ≔ data [ zero. | suc. (_ : N) ]

def R : Type ≔ sig ( (x :♭| _) .fst : N, y .snd : N )

axiom r0 : R

axiom r1 : R

axiom r2 : Id R r0 r1
