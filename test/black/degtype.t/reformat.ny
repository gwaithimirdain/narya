axiom A : Type
axiom a : A
def r : Id A a a ≔ refl {` 1 `} { {` 2 `} A {` 3 `} } {` 4 `} a {` 5 `}
def s : Id A a a ≔ refl ` one
  { ` two
  A ` three
  } ` four
  a
