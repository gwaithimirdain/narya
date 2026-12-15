option modal ≔ ambiflector

` Acting by a key on t A x P .fst also acts on the type N A of the argument x, whose A is keyed by η.  That type is zero-dimensional, and its arguments used to be left unacted, so acting on it again gave an anomaly.
def N (A : Type) : Type ≔ sig ( (_ :♮| _) .♮ : A )

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def t (A : Type) (x :♮| N A) (P : N (A #η #ε) → Type)
  : Σ (N A) (u ↦ P ((u :♮| _) .♮,))
  ≔ (?, ?)
