def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

{` But a vertex of a cube of variables can. `}
def vertex (A : Type) (B : A → Type)
  : Id ((u : Σ A B) → Σ A B) (u ↦ u) (u ↦ u)
  ≔ u ⤇ match u.0 [ (a, b) ↦ ? ]
