def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]

axiom P : ℕ → Type

def f (m n : ℕ) (p : P m) : ℕ ≔ match m, n [
| zero., _ ↦ zero.
| suc. _, zero. ↦ ?
| suc. m, suc. n ↦ ?]

def g (m n : ℕ) (p : P m) : ℕ ≔ match m, n [
| zero., _ ↦ zero.
| suc. k, zero. ↦ ?
| suc. m, suc. _ ↦ ?]

def h (m : ℕ) (p : P m) : ℕ ≔ match m [
| zero. ↦ zero.
| suc. zero. ↦ zero.
| suc. (suc. zero.) ↦ zero.
| suc. (suc. (suc. k)) ↦ ?]

synth in 0 p
synth in 1 m
synth in 1 p
synth in 2 k
synth in 3 m
synth in 3 p
synth in 4 p
