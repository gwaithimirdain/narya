def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]

def plus (m n : ℕ) : ℕ ≔ match n [ zero. ↦ m | suc. n ↦ suc. (plus m n) ]

notation(1) m "+" n ≔ plus m n

def List (A : Type) : Type ≔ data [ nil. | cons. (_ : A) (_ : List A) ]

notation(5) x "∷" xs … ≔ cons. x xs

axiom empty : List ℕ

notation(0) "∅" ≔ empty

def exists (P : ℕ → Type) : Type ≔ sig (x : ℕ, p : P x)

notation(0) "∃" x "," P … ≔ exists (x ↦ P)

axiom m : ℕ

axiom n : ℕ
