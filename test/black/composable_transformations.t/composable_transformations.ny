option modal ≔ composable transformations

def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]
def ▱ (A :▱| DomType) : CodType ≔ data [ ▱. (_ :▱| A) ]
def ▹ (A :▹| DomType) : CodType ≔ data [ ▹. (_ :▹| A) ]

` The two generating 2-cells, alpha : ○ ⇒ ▱ and beta : ▱ ⇒ ▹, each induce a function by
` relocking the field.
def alpha_map (A :○| DomType) (u : ○ A) : ▱ A ≔ match u [ ○. x ↦ ▱. x ]
def beta_map (A :▱| DomType) (u : ▱ A) : ▹ A ≔ match u [ ▱. x ↦ ▹. x ]

` There is no separate generator for the composite ○ ⇒ ▹; since the theory is locally posetal,
` the vertical composite beta ∘ alpha is automatically the unique such cell, and it induces this
` function directly.
def gamma_map (A :○| DomType) (u : ○ A) : ▹ A ≔ match u [ ○. x ↦ ▹. x ]

` Composing alpha_map and beta_map agrees with gamma_map.
def composed (A :○| DomType) (u : ○ A) : ▹ A ≔ beta_map A (alpha_map A u)

def composed_ok (A :○| DomType) (u : ○ A) : Id (▹ A) (composed A u) (gamma_map A u) ≔
  match u [ ○. x ↦ refl (▹. x) ]
