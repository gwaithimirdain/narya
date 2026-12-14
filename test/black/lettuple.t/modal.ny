option modal ≔ spatial

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def swap (A B :♭| Type) (u :♭| prod A B) : prod B A ≔
  let (a, b) :♭| _ ≔ u in
  (b, a)
