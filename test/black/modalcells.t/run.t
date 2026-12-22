The -modalcells flag renames the generating 2-cells of the mode theory, so the
unit of the adjunction can be referenced as a key by its new name "myeta".

  $ narya modalcells.ny

The old default name "η" is no longer recognized once the cell has been renamed.

  $ narya oldname.ny
   ￫ error[E1706]
   ￭ $TESTCASE_ROOT/oldname.ny
   7 | def needs_key (A : Disc) (x :□△| A) : □△□△ A ≔ □△□△. (x #η)
     ^ unknown modal cell η
  
  [1]


Passing the wrong number of modal cell names is an error.

  $ narya -e "option modal ≔ adjunction (modalcells ≔ onlyone) echo 1"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ adjunction (modalcells ≔ onlyone) echo 1
     ^ invalid type theory options:
       wrong number of modal cell names for adjunction mode theory (need 2)
  
  [1]

A locally posetal theory has no nameable cells, so any -modalcells names are rejected.

  $ narya -e 'option modal ≔ spatial (modalcells ≔ x) def foo : Type ≔ Type'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ spatial (modalcells ≔ x) def foo : Type ≔ Type
     ^ invalid type theory options:
       wrong number of modal cell names for spatial mode theory (need 0)
  
  [1]

The supplied names are sanity-checked.  Mode names may not be reserved words,
and no name may be an invalid identifier.

  $ narya -e 'option modal ≔ adjunction (modes ≔ in Type) def foo : Type ≔ Type'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | option modal ≔ adjunction (modes ≔ in Type) def foo : Type ≔ Type
     ^ parse error: invalid syntax
  
  [1]

  $ narya -e 'option modal ≔ adjunction (modalities ≔ _x □) def foo : Type ≔ Type'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ adjunction (modalities ≔ _x □) def foo : Type ≔ Type
     ^ invalid type theory options:
       modality name '_x' is not a valid identifier
  
  [1]

No modality can be named "id", since that is how identity modalities are displayed, nor can single-character modalities compose to it.

  $ narya -e 'option modal ≔ adjunction (modalities ≔ id □) def foo : Type ≔ Type'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ adjunction (modalities ≔ id □) def foo : Type ≔ Type
     ^ invalid type theory options:
       modality name 'id' is reserved for identity modalities
  
  [1]

  $ narya -e 'option modal ≔ adjunction (modalities ≔ i d) def foo : Type ≔ Type'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ adjunction (modalities ≔ i d) def foo : Type ≔ Type
     ^ invalid type theory options:
       'id' is a concatenation of modality names, but is reserved for identity modalities
  
  [1]

But there is no ambiguity if the generators are printed with spaces between them.

  $ narya -e 'option modal ≔ composable functors (modalities ≔ i dd)' -e 'axiom A : AType'

Similarly, no modal cell can be named "id", since that is how identity cells are displayed.

  $ narya -e 'option modal ≔ adjunction (modalcells ≔ id eps) def foo : Type ≔ Type'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ adjunction (modalcells ≔ id eps) def foo : Type ≔ Type
     ^ invalid type theory options:
       modal cell name 'id' is reserved for identity cells
  
  [1]

Two modal cells can only share a name if neither of their vertical targets is a suffix of the other.  The counit and comultiplication of a comonad are both at Type, and the vertical target 1 of the counit is a suffix of everything.

  $ narya -e 'option modal ≔ comonad (modalcells ≔ A A) def foo : Type ≔ Type'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ comonad (modalcells ≔ A A) def foo : Type ≔ Type
     ^ invalid type theory options:
       modal cells named 'A' have overlapping vertical targets
  
  [1]

But the unit and counit of an adjunction are at Disc and Type respectively, so a key is resolved by its mode.

  $ narya -e 'option modal ≔ adjunction (modalcells ≔ A A)' -e 'def □△ (A : Disc) : Disc ≔ data [ □△. (_ :□△| A) ]' -e 'def □△□△ (A : Disc) : Disc ≔ data [ □△□△. (_ :□△□△| A) ]' -e 'def needs_key (A : Disc) (x :□△| A) : □△□△ A ≔ □△□△. (x #A)' -e 'echo needs_key'
  needs_key
    : (A : Disc) (x :□△| A) → □△□△ A
  

A modal cell may not share a name with a modality, since modalities and cells
are mixed in the parsing of keys.

  $ narya -e 'option modal ≔ adjunction (modalcells ≔ △ eps) def foo : Type ≔ Type'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ adjunction (modalcells ≔ △ eps) def foo : Type ≔ Type
     ^ invalid type theory options:
       modal cell name '△' is also a modality name
  
  [1]

When modalities are single characters, a modal cell name may not be a
concatenation of modality names, which would be ambiguous.

  $ narya -e 'option modal ≔ adjunction (modalcells ≔ △□ eps) def foo : Type ≔ Type'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ adjunction (modalcells ≔ △□ eps) def foo : Type ≔ Type
     ^ invalid type theory options:
       modal cell name '△□' is a concatenation of modality names, which is ambiguous when modalities are single characters
  
  [1]
