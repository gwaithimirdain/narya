def bool : Type ≔ data [ true. | false. ]

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def separate (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  (Q : (v0 v1 : prod A B) → Id (prod A B) v0 v1 → Type)
  : Q u0 u1 u2
  ≔ match u2 [ (a, b) ⤇ ? ]

def cube (A : Type) (B : A → Type)
  : Id ((u : Σ A B) → Σ A B) (u ↦ u) (u ↦ u)
  ≔ u ⤇ match u [ (a, b) ⤇ ? ]

def nested (u0 u1 : prod bool bool) (u2 : Id (prod bool bool) u0 u1)
  (Q : (v0 v1 : prod bool bool) → Id (prod bool bool) v0 v1 → Type)
  : Q u0 u1 u2
  ≔ match u2 [ (true., b) ⤇ ? | (false., b) ⤇ ? ]

{` A face that isn't a free variable gives let-bound faces of the new cubes. `}
def boundary (A B : Type) (f : bool → prod A B) (u1 : prod A B)
  (u2 : Id (prod A B) (f true.) u1) (Q : Id (prod A B) (f true.) u1 → Type)
  : Q u2
  ≔ match u2 [ (a, b) ⤇ ? ]

{` But if a face that isn't a free variable depends on one that is, the context can't be reordered: the free face is rebound to a tuple of variables in the new cubes, while faces of those same cubes are let-bound to projections of a term mentioning it.  So nothing is refined. `}
def cycle (A B : Type) (f : prod A B → prod A B) (u0 : prod A B)
  (u2 : Id (prod A B) u0 (f u0)) (Q : Id (prod A B) u0 (f u0) → Type)
  : Q u2
  ≔ match u2 [ (a, b) ⤇ ? ]

def swap (A : Type) (u0 : prod A A) (u2 : Id (prod A A) u0 (u0 .snd, u0 .fst))
  (Q : Id (prod A A) u0 (u0 .snd, u0 .fst) → Type)
  : Q u2
  ≔ match u2 [ (a, b) ⤇ ? ]

{` The dependence can also go through another variable, whose type mentions the free face. `}
def indirect (A B : Type) (P : prod A B → Type) (h : (v : prod A B) → P v → prod A B)
  (u0 : prod A B) (g : P u0) (u2 : Id (prod A B) u0 (h u0 g))
  (Q : Id (prod A B) u0 (h u0 g) → Type)
  : Q u2
  ≔ match u2 [ (a, b) ⤇ ? ]

{` If the discriminee isn't a free variable, nothing is refined, even if its boundary is. `}
def term (A B : Type) (u0 u1 : prod A B) (g : bool → Id (prod A B) u0 u1)
  (Q : (v0 v1 : prod A B) → Id (prod A B) v0 v1 → Type)
  : Q u0 u1 (g true.)
  ≔ match g true. [ (a, b) ⤇ ? ]

def idf (A B : Type) : prod A B → prod A B ≔ u ↦ u

{` A lower face of a larger cube can be split, together with its boundary, since the new cubes don't depend on the cube being split. `}
def subcube (A B : Type)
  : Id (Id (prod A B → prod A B) (idf A B) (idf A B)) (refl (idf A B))
      (refl (idf A B))
  ≔ u ⤇ match u.02 [ (a, b) ⤇ ? ]

def square (A B : Type)
  : Id (Id (prod A B → prod A B) (idf A B) (idf A B)) (refl (idf A B))
      (refl (idf A B))
  ≔ u ⤇ match u [ (a, b) ⤇ ? ]

{` With an explicit motive, nothing is refined, and only the top faces of the new cubes are free. `}
def motive (A B : Type) (u0 u1 : prod A B) (g : bool → Id (prod A B) u0 u1)
  ≔ match g true. return _ ↦ Id A (u0 .fst) (u1 .fst) [ (a, b) ⤇ ? ]
