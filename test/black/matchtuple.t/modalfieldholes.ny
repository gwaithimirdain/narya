option modal ≔ spatial

def N : Type ≔ data [ zero. | suc. (_ : N) ]

def M : Type ≔ sig ( (x :♭| _) .a : N, y .b : N )

def ♯ (A :♯| Type) : Type ≔ sig ( (_ :♭| _) .♯ : A )

def fields (Q : M → Type) (u : M) : Q u ≔ match u [ (p, q) ↦ ? ]

def nested (A :♯| Type) (x : ♯ (♯ A)) : ♯ A ≔ match x [ (_ ≔ (_ ≔ y)) ↦ ? ]
