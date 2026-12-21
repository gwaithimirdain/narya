option modal ≔ spatial

def bool : Type ≔ data [ true. | false. ]

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

{` A modal variable can be split at higher dimensions too, with its window inferred or given, and the new variables get its annotation. `}
def swap (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Id (prod A B) u0 u1)
  : Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst)
  ≔ match u2 [ (a, b) ↦ (b, a) ]

def swap' (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Id (prod A B) u0 u1)
  : Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst)
  ≔ match (u2 :♭| _) [ (a, b) ↦ (b, a) ]

def swap_eta (A B :♭| Type) (u0 u1 :♭| prod A B)
  (u2 :♭| Id (prod A B) u0 u1)
  : Id (Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst))
      (swap A B u0 u1 u2) (u2 .snd, u2 .fst)
  ≔ refl (u2 .snd, u2 .fst)

{` The new variable for a ♭-modal field is annotated by its right adjoint ♯. `}
def M : Type ≔ sig ( (x :♭| _) .a : bool, y .b : bool )

def idM (u0 u1 : M) (u2 : Id M u0 u1) : Id M u0 u1 ≔ match u2 [
| (p, q) ↦ (p, q)]

def idM_eta (u0 u1 : M) (u2 : Id M u0 u1)
  : Id (Id M u0 u1) (idM u0 u1 u2) u2
  ≔ refl u2

{` Nested patterns at higher dimensions under a window. `}
def second (u0 u1 :♭| prod bool bool) (u2 :♭| Id (prod bool bool) u0 u1)
  : Id bool (u0 .snd) (u1 .snd)
  ≔ match u0, u1, u2 [
| (_, _), (_, _), (true., b) ↦ b
| (_, _), (_, _), (false., b) ↦ b]
