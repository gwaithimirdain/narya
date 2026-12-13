option modal ≔ functor to coreflector

def ϕ (A :ϕ| DomType) : CodType ≔ data [ ϕ. (_ :ϕ| A) ]

def ♭ (A :♭| CodType) : CodType ≔ data [ ♭. (_ :♭| A) ]

{` A variable behind ♭ϕ can be used behind ϕ alone, by the counit of ♭ whiskered by ϕ. `}

def ε (A :♭ϕ| DomType) (x :♭ϕ| A) : ϕ A ≔ ϕ. x

def ♭ϕ (A :♭ϕ| DomType) (x :♭ϕ| A) : ♭ (ϕ A) ≔ ♭. (ϕ. x)

{` Comultiplication, including the whiskered one ♭ϕ ⇒ ♭♭ϕ for A. `}

def δ (A :♭ϕ| DomType) (u : ♭ (ϕ A)) : ♭ (♭ (ϕ A)) ≔ match u [
| ♭. y ↦ ♭. (♭. y)]

def ε♭ (A :♭ϕ| DomType) (v : ♭ (♭ (ϕ A))) : ♭ (ϕ A) ≔ match v [ ♭. w ↦ w ]

def ε♭∘δ (A :♭ϕ| DomType) (u : ♭ (ϕ A)) : Id (♭ (ϕ A)) (ε♭ A (δ A u)) u
  ≔ match u [ ♭. y ↦ refl (♭. y) ]
