def bool : Type ≔ data [ true. | false. ]

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def triple (A B C : Type) : Type ≔ sig ( one : A, two : B, three : C )

def rotate (A B C : Type) (u : triple A B C) : triple C A B ≔ match u [
| (three ≔ c, a, b) ↦ (c, a, b)]

def rotate_tuple (A B C : Type) (a : A) (b : B) (c : C)
  : Id (triple C A B) (rotate A B C (a, b, c)) (c, a, b)
  ≔ refl (c, a, b)

def middle (A B C : Type) (u : triple A B C) : A ≔ match u [
| (b, three ≔ c, a) ↦ b]

def middle_tuple (A B C : Type) (a : A) (b : B) (c : C)
  : Id A (middle A B C (a, b, c)) a
  ≔ refl a

{` The variables are still bound in the order of the fields, which matters when later fields depend on earlier ones. `}
def deep (P : bool → Type) (f : P true. → P false.) (u : Σ bool P)
  : P false.
  ≔ match u [ (snd ≔ p, fst ≔ true.) ↦ f p | (snd ≔ p, fst ≔ false.) ↦ p ]
