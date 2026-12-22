option parametric p (rel, Br) ≔ 2 and modal ≔ spatial

def W (X : Type) : Type ≔ data [ w. (_ : X) ]

axiom A : Type

def √ : Type ≔ codata [ (x :♭| _) .root.p : W A → W A ]

` A match inside the component of a modal higher field.
def mk (a :♯| A) : √ ≔ [ .root.p ↦ d ↦ match d [ w. y ↦ ? ] ]
