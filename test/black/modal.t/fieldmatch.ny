option modal ≔ coreflection

def W (A : Type) : Type ≔ data [ w. (_ : A) ]

def □ (A :□| Type) : Disc ≔ sig ( (_ :△| _) .□ : A )

` A match inside the component of a modal field, whose spine so far (t A) has
` to be transported behind the locks by the right and then the left adjoint.
def t (A :□| Type) : □ (W A → A) ≔ (□ ≔ d ↦ match d [ w. y ↦ y ],)

def t_computes (A :△□| Type) (a :△□| A) : Id A ((t A :△| _) .□ (w. a)) a
  ≔ refl a

` The same with a metavariable head, whose environment is transported.
def t' (A :□| Type) (B : Disc) (b : B) : □ (W A → A) ≔
  let rec g : □ (W A → A) ≔ (□ ≔ d ↦ match d [ w. y ↦ y ],) in g

def t'_computes (A :△□| Type) (B :△| Disc) (b :△| B) (a :△□| A)
  : Id A ((t' A B b :△| _) .□ (w. a)) a
  ≔ refl a

` A hole in such a match displays its context and type.
def t'' (A :□| Type) : □ (W A → W A) ≔ (□ ≔ d ↦ match d [ w. y ↦ ? ],)
