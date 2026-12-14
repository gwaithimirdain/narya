option modal ≔ spatial

def W (X : Type) : Type ≔ data [ w. (_ : X) ]

axiom A : Type

def √ : Type ≔ codata [ (x :♭| _) .root.e : W A → W A ]

` A match inside the component of a modal higher field.
def mk (a :♯| A) : √ ≔ [ .root.e ↦ d ↦ match d [ w. y ↦ ? ] ]
