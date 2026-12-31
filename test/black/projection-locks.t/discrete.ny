option parametric p (rel, Br) ≔ 2
and modal ≔ spatial (discrete ≔ p)

def N : Type ≔ data [ zero. | suc. (_ : N) ]

def R : Type ≔ sig ( (x :♭| _) .fst : N, y .snd : N )

def S : Type ≔ sig ( y .a : R, (x :♭| _) .b : R )

axiom f : N → S

axiom n0 : N

axiom n1 : N

axiom n2 : Br N n0 n1

echo f n0 .a .fst

echo f n0 .b .fst

echo rel f n2 .a .snd

echo refl f (refl n0) .b .fst
