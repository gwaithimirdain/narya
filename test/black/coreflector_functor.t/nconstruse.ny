option modal ≔ coreflector functor (modalities ≔ a b ○)

import "nconstr"

axiom A : CodType

axiom C : DomType

axiom c : C

axiom d : A

def WC : CodType ≔ data [ sup. (X :b| CodType) (f : (x :b| X) → A) ]

def WD : DomType ≔ data [ sup. (X :a| DomType) (f : (x :a| X) → C) ]

echo ((x :b| A) ⊘ d : WC)

echo ((x :a| C) ⊘ c : WD)
