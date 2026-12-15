def bool : Type ≔ data [ true. | false. ]

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

{` A higher-dimensional split ⤇ splits the discriminee together with its boundary into cubes of variables. `}
def swap (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  : Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst)
  ≔ match u2 [ (a, b) ⤇ (b.2, a.2) ]

def swap_tuple (A B : Type) (a0 a1 : A) (a2 : Id A a0 a1) (b0 b1 : B)
  (b2 : Id B b0 b1)
  : Id (Id (prod B A) (b0, a0) (b1, a1))
      (swap A B (a0, b0) (a1, b1) (a2, b2)) (b2, a2)
  ≔ refl (b2, a2)

def swap_eta (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  : Id (Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst))
      (swap A B u0 u1 u2) (u2 .snd, u2 .fst)
  ≔ refl (u2 .snd, u2 .fst)

{` Including a cube variable. `}
def swapcube (A B : Type)
  : Id ((u : prod A B) → prod B A) (u ↦ (u .snd, u .fst))
      (u ↦ (u .snd, u .fst))
  ≔ u ⤇ match u [ (a, b) ⤇ (b.2, a.2) ]

def swapcube_eta (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  : Id (Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst))
      (swapcube A B u2) (u2 .snd, u2 .fst)
  ≔ refl (u2 .snd, u2 .fst)

{` Nested patterns are higher-dimensional matches against the new cubes. `}
def second (u0 u1 : prod bool bool) (u2 : Id (prod bool bool) u0 u1)
  : Id bool (u0 .snd) (u1 .snd)
  ≔ match u2 [ (true., b) ⤇ b.2 | (false., b) ⤇ b.2 ]

{` In synthesizing position, a higher-dimensional split doesn't refine anything, and its type mustn't depend on its variables. `}
def synth_cube (A B C : Type) (f : A → A → C) (u0 u1 : prod A B)
  (u2 : Id (prod A B) u0 u1)
  ≔ match u2 [ (a, b) ⤇ f a.0 a.1 ]

def synth_cube_test (A B C : Type) (f : A → A → C) (u0 u1 : prod A B)
  (u2 : Id (prod A B) u0 u1)
  : Id C (synth_cube A B C f u0 u1 u2) (f (u0 .fst) (u1 .fst))
  ≔ refl (f (u0 .fst) (u1 .fst))
