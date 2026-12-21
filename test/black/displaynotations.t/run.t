This tests the "display notations" option, which controls whether constants
and constructors are printed using the notations associated to them.

  $ E="echo ((m + n) ∷ 2 ∷ ∅ : List ℕ)"
  $ S="echo ∃ x , Id ℕ (x + 2) m"

By default, notations are used:

  $ narya nots.ny -e "$E" -e "$S"
  (m + n) ∷ 2 ∷ ∅
    : List ℕ
  
  ∃ x , ℕ⁽ᵉ⁾ (suc. (suc. x)) m
    : Type
  

With -hide-notations, they are not, but they can still be parsed.  Numerals are
built-in, so they are not affected:

  $ narya -hide-notations nots.ny -e "$E" -e "$S"
  cons. (plus m n) (cons. 2 empty)
    : List ℕ
  
  exists (x ↦ ℕ⁽ᵉ⁾ (suc. (suc. x)) m)
    : Type
  

The interactive command has the same effect, and can be toggled:

  $ narya nots.ny -e "display notations := off" -e "$E" -e "display notations := toggle" -e "$E" -e "display notations := toggle" -e "$E" -e "display notations := on" -e "$E"
  cons. (plus m n) (cons. 2 empty)
    : List ℕ
  
  (m + n) ∷ 2 ∷ ∅
    : List ℕ
  
  cons. (plus m n) (cons. 2 empty)
    : List ℕ
  
  (m + n) ∷ 2 ∷ ∅
    : List ℕ
  
