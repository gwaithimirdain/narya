def bool : Type ≔ data [ true. | false. ]

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

{` A higher-dimensional split doesn't split the boundary of its discriminee, which behaves like a parameter: the new variables are ordinary variables, whose types are instantiated at the projections of the boundary. `}
def swap (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  : Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst)
  ≔ match u2 [ (a, b) ↦ (b, a) ]

def swap_tuple (A B : Type) (a0 a1 : A) (a2 : Id A a0 a1) (b0 b1 : B)
  (b2 : Id B b0 b1)
  : Id (Id (prod B A) (b0, a0) (b1, a1))
      (swap A B (a0, b0) (a1, b1) (a2, b2)) (b2, a2)
  ≔ refl (b2, a2)

def swap_eta (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  : Id (Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst))
      (swap A B u0 u1 u2) (u2 .snd, u2 .fst)
  ≔ refl (u2 .snd, u2 .fst)

{` Including a face of a cube variable. `}
def swapcube (A B : Type)
  : Id ((u : prod A B) → prod B A) (u ↦ (u .snd, u .fst))
      (u ↦ (u .snd, u .fst))
  ≔ u ⤇ match u [ (a, b) ↦ (b, a) ]

def swapcube_eta (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  : Id (Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst))
      (swapcube A B u2) (u2 .snd, u2 .fst)
  ≔ refl (u2 .snd, u2 .fst)

{` Nested patterns are matches against the new variables, whose boundaries are projections of the boundary of the discriminee.  So for a nested match to refine, the boundary must be split too. `}
def second (u0 u1 : prod bool bool) (u2 : Id (prod bool bool) u0 u1)
  : Id bool (u0 .snd) (u1 .snd)
  ≔ match u0, u1, u2 [
| (_, _), (_, _), (true., b) ↦ b
| (_, _), (_, _), (false., b) ↦ b]

{` Splitting the faces of a cube variable one at a time, in any order, splits them all. `}
def swapfaces (A B : Type)
  : Id ((u : prod A B) → prod B A) (u ↦ (u .snd, u .fst))
      (u ↦ (u .snd, u .fst))
  ≔ u ⤇ match u.2 [
| (a2, b2) ↦ match u.0 [ (a0, b0) ↦ match u.1 [ (a1, b1) ↦ (b2, a2) ] ]]

{` In a deep match against a higher-dimensional datatype, a tuple pattern for a constructor argument splits only its top face, so to split the faces of its boundary too they must be given explicitly. `}
def D (A B : Type) : Type ≔ data [ c. (_ : prod A B) ]

def sndD (A B : Type) : D A B → B ≔ [ c. u ↦ u .snd ]

def deep (A B : Type) (d0 d1 : D A B) (d2 : Id (D A B) d0 d1)
  : Id B (sndD A B d0) (sndD A B d1)
  ≔ match d2 [ c. {(a0, b0)} {(a1, b1)} (a, b) ↦ b ]

{` With ⤇, the constructor argument is a cube variable, and its tuple pattern splits only its top face, as a zero-dimensional split. `}
def deep_cube (A B : Type) (d0 d1 : D A B) (d2 : Id (D A B) d0 d1)
  : Id B (sndD A B d0) (sndD A B d1)
  ≔ match d2 [ c. (a, b) ⤇ b ]

{` In synthesizing position, a higher-dimensional split doesn't refine anything, and its type mustn't depend on its variables. `}
def synth_cube (A B C : Type) (f : A → A → C) (u0 u1 : prod A B)
  (u2 : Id (prod A B) u0 u1)
  ≔ match u2 [ (a, b) ↦ refl f a a ]

def synth_cube_test (A B C : Type) (f : A → A → C) (u0 u1 : prod A B)
  (u2 : Id (prod A B) u0 u1)
  : Id (Id C (f (u0 .fst) (u0 .fst)) (f (u1 .fst) (u1 .fst)))
      (synth_cube A B C f u0 u1 u2) (refl f (u2 .fst) (u2 .fst))
  ≔ refl (refl f (u2 .fst) (u2 .fst))
