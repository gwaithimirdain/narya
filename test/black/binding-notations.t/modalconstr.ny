option modal ≔ spatial

axiom A : Type

axiom C : Type

axiom c : C

def Plain : Type ≔ data [
| sup. (X : Type) (f : X → C)
| pair. (X : Type) (f : X → C) ]

def Sharp : Type ≔ data [
| sup. (X : Type) (f : (x :♯| X) → C)
| pair. (X : Type) (f : (x :♯| X) → C) ]

axiom f : A → C

axiom g : (x :♯| A) → C

` A notation for a constructor can allow any modality
notation(1) (x :_| X) "⊗" Y ≔ sup. X (x ↦ Y)

` Or only identity modalities, in which case it isn't used to display others
notation(1) (x : X) "×" Y ≔ pair. X (x ↦ Y)
