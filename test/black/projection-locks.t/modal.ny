option modal ≔ spatial

def N : Type ≔ data [ zero. | suc. (_ : N) ]

def C : Type ≔ codata [ (x :♭| _) .fld : N | (x :♭| _) .next : C ]
