option parametric p (rel, Br) ≔ 2
and modal ≔ coreflector (discrete ≔ p)

axiom A : Type

axiom B : (x :♭| A) → Type

axiom C : Type

axiom h : (X :♭| Type) → (f :♭| (x :♭| X) → Type) → C

axiom H : Br ((X :♭| Type) → (f :♭| (x :♭| X) → Type) → C) h h

axiom g : (x :♭| A) → C

axiom I : Br ((x :♭| A) → C) g g → Type

axiom k : (Z : Type) → (X :♭| Type) → (f :♭| (x :♭| X) → Type) → C

axiom K : Br ((Z : Type) → (X :♭| Type) → (f :♭| (x :♭| X) → Type) → C) k k

axiom D : Br Type A A

axiom l : ((x :♭| A) → C) → C

axiom L : Br (((x :♭| A) → C) → C) l l
