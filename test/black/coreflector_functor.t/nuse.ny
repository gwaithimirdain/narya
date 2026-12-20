option modal ≔ coreflector functor (modalities ≔ a b ○)

import "nprelude"

axiom A : CodType

axiom C : DomType

echo (x :b| A) ⊗ A

echo (x :a| C) ⊠ C

echo (x :○a| C) ⊙ A

` An eta-expanded argument is displayed with the binder's actual modality.
axiom F : (x :b| A) → CodType

echo S A F
