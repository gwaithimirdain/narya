option parametric p (rel, Br) ≔ 2

def N : Type ≔ data [ zero. | suc. (_ : N) ]

def Bool : Type ≔ data [ true. | false. ]

def √N : Type ≔ codata [ x .root.p : N ]

axiom f : N → √N
