option parametric p (rel, Br) ≔ 2
and modal ≔ spatial (discrete ≔ p)

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def eq (A : Type) (a : A) : A → Type ≔ data [ rfl. : eq A a a ]

def f (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1)
  : Br A (u0 .fst) (u1 .fst)
  ≔ match u2 [ (a, b) ⤇ a.2 ]

about f

def f_eq (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1)
  : eq (Br A (u0 .fst) (u1 .fst)) (f A B u0 u1 u2) (u2 .fst)
  ≔ rfl.

{` Degenerating the environment, which is filtered by the window `}
def rel_f (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1)
  : eq (Br (Br A) (rel (u0 .fst)) (rel (u1 .fst)) (u2 .fst) (u2 .fst))
      (rel f A B u0 u1 u2) (rel (u2 .fst))
  ≔ rfl.

{` The same for an explicit motive, where the boundary is let-bound `}
def motive (A B C :♭| Type) (g :♭| C → prod A B)
  (Q : (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1) → Type)
  (q : (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1) → Q u0 u1 u2)
  (c0 c1 :♭| C) (c2 :♭| Br C c0 c1)
  : Q (g c0) (g c1) (rel g c2)
  ≔ match (rel g c2 :♭| _) return u2 ↦ Q (g c0) (g c1) u2 [
| (a, b) ⤇ q (a.0, b.0) (a.1, b.1) (a.2, b.2)]
