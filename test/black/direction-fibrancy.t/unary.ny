option parametric p (rel, Br) ≔ 1
{` Transport along e in the p-instantiations of a record type, a function type and an identity type, which needs the fibrancy of p-instantiated types. `}
axiom A : Type
def P : Type ≔ sig (fst : A, snd : A)
axiom v : P
axiom v' : P
axiom e : Id P v v'
axiom b : Br P v
def F ≔ refl ((x : P) ↦ Br P x) e
echo F .trr b .fst
echo F .liftr b .snd
echo F .trl (F .trr b) .fst

axiom T : Type
axiom C : T → Type
axiom t : T
axiom t' : T
axiom et : Id T t t'
axiom g : Br ((x : C t) → A) (_ ↦ v .fst)
def G ≔ refl ((y : T) ↦ Br ((x : C y) → A) (_ ↦ v .fst)) et
echo G .trr g

axiom h : Br (Id P v v) (refl v)
echo refl ((y : P) ↦ Br (Id P y y) (refl y)) e .trr h .fst

{` The other order: transport along e in an identity type of p-instantiations. `}
axiom b' : Br P v'
axiom b1 : Br P v
axiom b1' : Br P v'
axiom c : Id (Br P v) b b1
axiom f0 : refl (Br P) e b b'
axiom f1 : refl (Br P) e b1 b1'
echo refl ((x : P) ↦ Id (Br P x)) e f0 f1 .trr c .fst
echo refl ((x : P) ↦ Id (Br P x)) e f0 f1 .liftr c .snd
