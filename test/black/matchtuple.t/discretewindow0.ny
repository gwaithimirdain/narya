option parametric w (rel, Br) ≔ 0
and modal ≔ spatial (discrete ≔ w)

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def eq (A : Type) (a : A) : A → Type ≔ data [ rfl. : eq A a a ]

def f (A B :♭| Type) (u :♭| Br (prod A B) .) : Br A . ≔ match u [
| (a, b) ↦ a]

about f

def f_eq (A B :♭| Type) (u :♭| Br (prod A B) .)
  : eq (Br A .) (f A B u) (u .fst)
  ≔ rfl.

def rel_f (A B :♭| Type) (u :♭| Br (prod A B) .)
  : eq (Br (Br A) . .) (rel f A B u) (rel (u .fst))
  ≔ rfl.
