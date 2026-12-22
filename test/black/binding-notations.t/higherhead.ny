option parametric p (rel, Br) ≔ 2
and modal ≔ coreflector (discrete ≔ p)

axiom A : Type

axiom B : (x :♭| A) → Type

axiom C : Type

axiom h : (X :♭| Type) → (f :♭| (x :♭| X) → Type) → C

axiom H : Br ((X :♭| Type) → (f :♭| (x :♭| X) → Type) → C) h h
