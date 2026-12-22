option modal ≔ spatial

import "modalconstr"

echo ((x : A) ⊗ f x : Plain)

echo (A ⊗ c : Plain)

echo ((x :♯| A) ⊗ g x : Sharp)

echo ((_ :♯| A) ⊗ c : Sharp)

echo ((x : A) × f x : Plain)

echo (A × c : Plain)

echo (pair. A (x ↦ g x) : Sharp)

echo (pair. A (_ ↦ c) : Sharp)
