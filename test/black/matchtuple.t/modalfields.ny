option modal ≔ spatial

def N : Type ≔ data [ zero. | suc. (_ : N) ]

{` The new variable for a ♭-modal field is annotated by its right adjoint ♯. `}
def M : Type ≔ sig ( (x :♭| _) .a : N, y .b : N )

def swap (u : M) : M ≔ match u [ (b ≔ q, a ≔ p) ↦ (p, q) ]

def swap_eta (u : M) : Id M (swap u) u ≔ refl u

def swap_tuple : Id M (swap (zero., suc. zero.)) (zero., suc. zero.)
  ≔ refl (zero., suc. zero.)

def pred (u : M) : N ≔ match u [ (_, zero.) ↦ zero. | (_, suc. n) ↦ n ]

def ♯ (A :♯| Type) : Type ≔ sig ( (_ :♭| _) .♯ : A )

{` Nested modal fields compose their modalities. `}
def join (A :♯| Type) (x : ♯ (♯ A)) : ♯ A ≔ match x [
| (_ ≔ (_ ≔ y)) ↦ (_ ≔ y)]

def join_tuple (A :♯| Type) (a :♯| A)
  : Id (♯ A) (join A (_ ≔ (_ ≔ a))) (_ ≔ a)
  ≔ refl (_ ≔ a)
