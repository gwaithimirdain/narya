option modal ≔ spatial

def N : Type ≔ data [ zero. | suc. (_ : N) ]

def M : Type ≔ sig ( (x :♭| _) .a : N, y .b : N )

def P : Type ≔ sig ( one : N, two : M )

axiom u0 : P

axiom u1 : P

axiom u2 : Id P u0 u1

def get (u : P) : M ≔ let (c, (p, _)) ≔ u in (p, c)
