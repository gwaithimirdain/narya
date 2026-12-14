option parametric p (rel, Br) ≔ 2
and modal ≔ spatial (discrete ≔ p)

def N : Type ≔ data [ zero. | suc. (_ : N) ]

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

{` With a nonparametric window, the projections are evaluated at the filtered dimension. `}
def h (u :♭| prod N N) (n : N) : prod N N ≔ match u [ (a, b) ↦ (a, n) ]

axiom n0 : N

axiom n1 : N

axiom n2 : Br N n0 n1
