option modal ≔ spatial

def N : Type ≔ data [ zero. | suc. (_ : N) ]

def M : Type ≔ sig ( (x :♭| _) .a : N, y .b : N )

def ♯ (A :♯| Type) : Type ≔ sig ( (_ :♭| _) .♯ : A )

def fields (u : M) : N ≔ let (b ≔ q, a ≔ p) ≔ u in ?

def nested (A :♯| Type) (x : ♯ (♯ A)) : ♯ A ≔ let (_ ≔ (_ ≔ y)) ≔ x in ?
