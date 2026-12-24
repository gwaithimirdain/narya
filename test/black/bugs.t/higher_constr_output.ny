def seg : Type ≔ data [ zero. | one. | seg. : Id seg zero. one. ]

def trunc (A : Type) : Type ≔ data [
| in. (a : A)
| eq. (x y : trunc A) : Id (trunc A) x y ]

axiom A : Type

def fam : A → Type ≔ data [
| pt. (a : A) : fam a
| eq. (a : A) (x y : fam a) : Id (fam a) x y ]
