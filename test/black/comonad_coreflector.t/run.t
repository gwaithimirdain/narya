  $ narya -v cc.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ comonad with coreflector
  
   ￫ info[I0000]
   ￮ constant ♭ defined
  
   ￫ info[I0000]
   ￮ constant □ defined
  
   ￫ info[I0000]
   ￮ constant ε♭ defined
  
   ￫ info[I0000]
   ￮ constant ε□ defined
  
   ￫ info[I0000]
   ￮ constant Δ♭ defined
  
   ￫ info[I0000]
   ￮ constant δ□ defined
  
   ￫ info[I0000]
   ￮ constant μ♭ defined
  
   ￫ info[I0000]
   ￮ constant μ♭□♭ defined
  
   ￫ info[I0000]
   ￮ constant ε♭□ defined
  
   ￫ info[I0000]
   ￮ constant Δ♭□ defined
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant first defined
  
   ￫ info[I0000]
   ￮ constant second defined
  

Since □ is not idempotent, there are two distinct cells □□ ⇒ □, so neither is picked automatically.

  $ narya cc.ny -e "def ambiguous (x :□□| A) : □ A ≔ □. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def ambiguous (x :□□| A) : □ A ≔ □. x
     ^ use of □□ variable behind □ lock requires a key
  
  [1]

And they are different.

  $ narya cc.ny -e "def different (x :□□| A) : Id (□ A) (first x) (second x) ≔ refl _"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def different (x :□□| A) : Id (□ A) (first x) (second x) ≔ refl _
     ^ term synthesized type
         □⁽ᵉ⁾ (Id A) (□. (x #ε□)) (□. (x #ε□))
       but is being checked against type
         □⁽ᵉ⁾ (Id A) (□. (x #ε□.□)) (□. (x #ε□))
       unequal head terms:
         x #ε□
       does not equal
         x #ε□.□
  
  [1]

Likewise for □♭□ ⇒ □, where the ♭ is discarded either way.

  $ narya cc.ny -e "def ambiguous (x :□♭□| A) : □ A ≔ □. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def ambiguous (x :□♭□| A) : □ A ≔ □. x
     ^ use of □♭□ variable behind □ lock requires a key
  
  [1]

There are no cells between ♭ and □, nor any that move a ♭ past a □.

  $ narya cc.ny -e "def none (x :□| A) : ♭ A ≔ ♭. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def none (x :□| A) : ♭ A ≔ ♭. x
     ^ use of □ variable behind ♭ lock requires a key
  
  [1]

  $ narya cc.ny -e "def none (x :♭| A) : □ A ≔ □. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def none (x :♭| A) : □ A ≔ □. x
     ^ use of ♭ variable behind □ lock requires a key
  
  [1]

  $ narya cc.ny -e "def none (x :♭□| A) : □ (♭ A) ≔ □. (♭. x)"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def none (x :♭□| A) : □ (♭ A) ≔ □. (♭. x)
     ^ use of ♭□ variable behind □♭ lock requires a key
  
  [1]

The coreflector cells can't be renamed, but the comonad ones can.

  $ narya -v -e "option modal ≔ comonad with coreflector (modalcells ≔ e d)" -e "axiom A : Type" -e "def □ (A :□| Type) : Type ≔ data [ □. (_ :□| A) ]" -e "def first (x :□□| A) : □ A ≔ □. (x #e.□)"
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ comonad with coreflector (modalcells ≔ e d)
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant □ defined
  
   ￫ info[I0000]
   ￮ constant first defined
  
