def bool : Type ≔ data [ true. | false. ]

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def triple (A B C : Type) : Type ≔ sig ( one : A, two : B, three : C )

{` The matched variable is replaced by the tuple of the new variables. `}
def refine (P : bool → Type) (Q : Σ bool P → Type) (u : Σ bool P) : Q u
  ≔ match u [ (a, p) ↦ ? ]

def deep (P : bool → Type) (Q : Σ bool P → Type) (u : Σ bool P) : Q u
  ≔ match u [ (true., p) ↦ ? | (false., p) ↦ ? ]

{` When the discriminee can't be split, the variables are free and nothing is refined. `}
def nonvar (A B : Type) (f : A → prod A B) (x : A) : B ≔ match f x [
| (a, b) ↦ ?]

def letbound (A B : Type) (u : prod A B) : A ≔
  let v : prod B A ≔ (u .snd, u .fst) in
  match v [ (b, a) ↦ ? ]

{` A variable let-bound to a free variable is split like that variable. `}
def letvar (A B : Type) (u : prod A B) : B ≔
  let v ≔ u in
  match v [ (a, b) ↦ ? ]

{` With labels out of order, the variables are still bound in the order of the fields. `}
def reordered (A B C : Type) (u : triple A B C) : C ≔ match u [
| (three ≔ c, two ≔ b, one ≔ a) ↦ ?]
