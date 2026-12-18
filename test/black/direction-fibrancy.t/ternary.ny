option parametric q (qrel, Qr) ≔ 3
{` Transport along e in the q-instantiations of a record type, a function type and an identity type, which needs the fibrancy of q-instantiated types. `}
axiom A : Type
def P : Type ≔ sig (fst : A, snd : A)
axiom v : P
axiom v' : P
axiom e : Id P v v'
axiom u1 : P
axiom u2 : P
axiom b : Qr P v u1 u2
def F ≔ refl ((x : P) ↦ Qr P x u1 u2) e
echo F .trr b .fst
echo F .liftr b .snd
echo F .trl (F .trr b) .fst

axiom T : Type
axiom C : T → Type
axiom t : T
axiom t' : T
axiom et : Id T t t'
axiom g : Qr ((x : C t) → A) (_ ↦ v .fst) (_ ↦ u1 .fst) (_ ↦ u2 .fst)
def G ≔ refl ((y : T) ↦ Qr ((x : C y) → A) (_ ↦ v .fst) (_ ↦ u1 .fst) (_ ↦ u2 .fst)) et
echo G .trr g

axiom h : Qr (Id P v v) (refl v) (refl v) (refl v)
echo refl ((y : P) ↦ Qr (Id P y y) (refl y) (refl y) (refl y)) e .trr h .fst
