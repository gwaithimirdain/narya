option modal ≔ spatial

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def hole (A B :♭| Type) (Q : (v :♭| prod A B) → Type) (u :♭| prod A B)
  : Q u
  ≔ match u [ (a, b) ↦ ? ]
