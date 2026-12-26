def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]

axiom P : ℕ → Type

def f (m n : ℕ) (p : P m) : ℕ ≔ match m, n [
| zero., _ ↦ zero.
| suc. k, zero. ↦ p
| suc. m, suc. n ↦ p]
