The coreflector functor mode theory has two modes, each with a coreflector, and a functor ○ between them that commutes with them.

  $ narya -v cf.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ coreflector functor (modalities ≔ ♭ ♮ ○)
  
   ￫ info[I0000]
   ￮ constant εD defined
  
   ￫ info[I0000]
   ￮ constant εC defined
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ○ε defined
  
   ￫ info[I0000]
   ￮ constant ε○ defined
  
   ￫ info[I0000]
   ￮ constant ♮○ defined
  
   ￫ info[I0000]
   ￮ constant ○♭ defined
  
   ￫ info[I0000]
   ￮ constant to defined
  
   ￫ info[I0000]
   ￮ constant fro defined
  
   ￫ info[I0000]
   ￮ constant n1 defined
  
   ￫ info[I0000]
   ￮ constant n2 defined
  
   ￫ info[I0000]
   ￮ constant n3 defined
  
  εD
    : (A :♭| DomType) (x :♭| A) → A
  
  εC
    : (A :♮| CodType) (x :♮| A) → A
  
  n1
    : (A :○♭| DomType) (x :♮♮○♭♭| A) → ○♭ A
  

There is no cell ○ ⇒ ○♭, nor ○ ⇒ ♮○.

  $ narya -e "option modal ≔ coreflector functor (modalities ≔ ♭ ♮ ○)" -e "def ○♭ (A :○♭| DomType) : CodType ≔ data [ ○♭. (_ :○♭| A) ]" -e "def bad (A :○| DomType) (x :○| A) : ○♭ A ≔ ○♭. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ○♭ A ≔ ○♭. x
     ^ use of ○ variable behind ○♭ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ○♭ A ≔ ○♭. x
     ^ use of ○ variable behind ○♭ lock requires a key
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (modalities ≔ ♭ ♮ ○)" -e "def ♮○ (A :♮○| DomType) : CodType ≔ data [ ♮○. (_ :♮○| A) ]" -e "def bad (A :○| DomType) (x :○| A) : ♮○ A ≔ ♮○. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ♮○ A ≔ ♮○. x
     ^ use of ○ variable behind ♮○ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ♮○ A ≔ ♮○. x
     ^ use of ○ variable behind ♮○ lock requires a key
  
  [1]
