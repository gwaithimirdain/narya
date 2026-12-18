option parametric p (rel, Br) ≔ 2
{` Transport along e in the p-instantiations of a record type, a function type and an identity type, which needs the fibrancy of p-instantiated types. `}
axiom A : Type
def P : Type ≔ sig (fst : A, snd : A)
axiom v : P
axiom v' : P
axiom e : Id P v v'
axiom u1 : P
axiom b : Br P v u1
def F ≔ refl ((x : P) ↦ Br P x u1) e
echo F .trr b .fst
echo F .liftr b .snd
echo F .trl (F .trr b) .fst

axiom T : Type
axiom C : T → Type
axiom t : T
axiom t' : T
axiom et : Id T t t'
axiom g : Br ((x : C t) → A) (_ ↦ v .fst) (_ ↦ u1 .fst)
def G ≔ refl ((y : T) ↦ Br ((x : C y) → A) (_ ↦ v .fst) (_ ↦ u1 .fst)) et
echo G .trr g

axiom h : Br (Id P v v) (refl v) (refl v)
echo refl ((y : P) ↦ Br (Id P y y) (refl y) (refl y)) e .trr h .fst
