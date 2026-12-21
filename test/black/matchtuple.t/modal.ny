option modal ≔ spatial

def bool : Type ≔ data [ true. | false. ]

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

{` A modal variable can be split, with its window inferred or given, and the new variables get its annotation. `}
def swap (A B :♭| Type) (u :♭| prod A B) : prod B A ≔ match u [
| (a, b) ↦ (b, a)]

def swap' (A B :♭| Type) (u :♭| prod A B) : prod B A ≔ match (u :♭| _) [
| (a, b) ↦ (b, a)]

def swap_tuple (A B :♭| Type) (a :♭| A) (b :♭| B)
  : Id (prod B A) (swap A B (a, b)) (b, a)
  ≔ refl (b, a)

def swap_eta (A B :♭| Type) (u :♭| prod A B)
  : Id (prod B A) (swap A B u) (u .snd, u .fst)
  ≔ refl (u .snd, u .fst)

def deep (u :♭| prod bool bool) : bool ≔ match u [
| (true., b) ↦ b
| (false., _) ↦ false.]
