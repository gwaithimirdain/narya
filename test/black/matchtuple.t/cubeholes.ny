def bool : Type ≔ data [ true. | false. ]

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def separate (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  (Q : (v0 v1 : prod A B) → Id (prod A B) v0 v1 → Type)
  : Q u0 u1 u2
  ≔ match u2 [ (a, b) ↦ ? ]

{` A cube variable behaves like the separate variables, but the faces of its boundary are rebound to a new cube, since the new variables must come between them and the discriminee in the context. `}
def cube (A : Type) (B : A → Type)
  : Id ((u : Σ A B) → Σ A B) (u ↦ u) (u ↦ u)
  ≔ u ⤇ match u [ (a, b) ↦ ? ]

{` A nested match against a new variable doesn't refine, since its boundary consists of projections of the boundary of the discriminee. `}
def nested (u0 u1 : prod bool bool) (u2 : Id (prod bool bool) u0 u1)
  (Q : (v0 v1 : prod bool bool) → Id (prod bool bool) v0 v1 → Type)
  : Q u0 u1 u2
  ≔ match u2 [ (true., b) ↦ ? | (false., b) ↦ ? ]

{` But it does if the boundary is split as well. `}
def nested_boundary (u0 u1 : prod bool bool)
  (u2 : Id (prod bool bool) u0 u1)
  (Q : (v0 v1 : prod bool bool) → Id (prod bool bool) v0 v1 → Type)
  : Q u0 u1 u2
  ≔ match u0, u1, u2 [
| (_, b0), (_, b1), (true., b) ↦ ?
| (_, b0), (_, b1), (false., b) ↦ ?]

{` A face of the boundary needn't be a free variable. `}
def boundary (A B : Type) (f : bool → prod A B) (u1 : prod A B)
  (u2 : Id (prod A B) (f true.) u1) (Q : Id (prod A B) (f true.) u1 → Type)
  : Q u2
  ≔ match u2 [ (a, b) ↦ ? ]

{` Even a face that isn't a free variable and depends on one that is, since the boundary isn't rebound. `}
def cycle (A B : Type) (f : prod A B → prod A B) (u0 : prod A B)
  (u2 : Id (prod A B) u0 (f u0)) (Q : Id (prod A B) u0 (f u0) → Type)
  : Q u2
  ≔ match u2 [ (a, b) ↦ ? ]

def swap (A : Type) (u0 : prod A A)
  (u2 : Id (prod A A) u0 (u0 .snd, u0 .fst))
  (Q : Id (prod A A) u0 (u0 .snd, u0 .fst) → Type)
  : Q u2
  ≔ match u2 [ (a, b) ↦ ? ]

{` The dependence can also go through another variable, whose type mentions the free face. `}
def indirect (A B : Type) (P : prod A B → Type)
  (h : (v : prod A B) → P v → prod A B) (u0 : prod A B) (g : P u0)
  (u2 : Id (prod A B) u0 (h u0 g)) (Q : Id (prod A B) u0 (h u0 g) → Type)
  : Q u2
  ≔ match u2 [ (a, b) ↦ ? ]

{` If the discriminee isn't a free variable, nothing is refined. `}
def term (A B : Type) (u0 u1 : prod A B) (g : bool → Id (prod A B) u0 u1)
  (Q : (v0 v1 : prod A B) → Id (prod A B) v0 v1 → Type)
  : Q u0 u1 (g true.)
  ≔ match g true. [ (a, b) ↦ ? ]

def idf (A B : Type) : prod A B → prod A B ≔ u ↦ u

{` A lower face of a larger cube can be split.  The faces of its boundary are rebound, while the faces of the cube that depend on it remain after the new variables. `}
def subcube (A B : Type)
  : Id (Id (prod A B → prod A B) (idf A B) (idf A B)) (refl (idf A B))
      (refl (idf A B))
  ≔ u ⤇ match u.02 [ (a, b) ↦ ? ]

def square (A B : Type)
  : Id (Id (prod A B → prod A B) (idf A B) (idf A B)) (refl (idf A B))
      (refl (idf A B))
  ≔ u ⤇ match u [ (a, b) ↦ ? ]

{` Splitting the faces of a cube variable one at a time, in any order, splits them all. `}
def faces (A B : Type) : Id ((u : prod A B) → prod A B) (u ↦ u) (u ↦ u)
  ≔ u ⤇ match u.2 [
| (a2, b2) ↦ match u.0 [ (a0, b0) ↦ match u.1 [ (a1, b1) ↦ ? ] ]]

def faces′ (A B : Type) : Id ((u : prod A B) → prod A B) (u ↦ u) (u ↦ u)
  ≔ u ⤇ match u.0 [
| (a0, b0) ↦ match u.1 [ (a1, b1) ↦ match u.2 [ (a2, b2) ↦ ? ] ]]

{` With an explicit motive, nothing is refined. `}
def motive (A B : Type) (u0 u1 : prod A B) (g : bool → Id (prod A B) u0 u1)
  ≔ match g true. return _ ↦ Id A (u0 .fst) (u1 .fst) [ (a, b) ↦ ? ]

{` A later let-binding of a rebound face is displayed as bound to it. `}
def alias (A B : Type)
  : Id (prod A B → prod B A) (u ↦ (u .snd, u .fst)) (u ↦ (u .snd, u .fst))
  ≔ u ⤇ match u.2 [ (a, b) ↦ let v ≔ u.0 in ? ]

def unit : Type ≔ sig ()

{` A let-binding inside the bound term of a let rec comes after the alias of the let rec's variable.  The alias doesn't extend the checked context, so it mustn't shift the level of the variable that the let-binding is bound to.  Here the checked entry just after x is the cube that rebinds the boundary of w, whose refined face w.0 no visible face is bound to, so a level off by one would display v in its place. `}
def letrec_alias (A B : Type)
  : Id ((x : prod A B) → (w : unit) → prod A B) (x w ↦ x) (x w ↦ x)
  ≔ x ⤇ w ⤇ match w.2 [
| () ↦ match w.0 [
  | () ↦ let rec g : prod A B ≔ (let v ≔ x.0 in ?) in x.2]]
