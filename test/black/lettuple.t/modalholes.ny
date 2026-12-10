option modal ≔ spatial

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def hole (A B :♭| Type) (u :♭| prod A B) : A ≔
  let (a, b) :♭| prod A B ≔ u in
  ?
