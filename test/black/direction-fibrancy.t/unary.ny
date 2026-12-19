option parametric q (qrel, Qr) ≔ 1
{` Transport along e in the q-instantiations of a record type, a function type and an identity type, which needs the fibrancy of q-instantiated types. `}
axiom A : Type
def P : Type ≔ sig (fst : A, snd : A)
axiom v : P
axiom v' : P
axiom e : Id P v v'
axiom b : Qr P v
def F ≔ refl ((x : P) ↦ Qr P x) e
echo F .trr b .fst
echo F .liftr b .snd
echo F .trl (F .trr b) .fst

axiom T : Type
axiom C : T → Type
axiom t : T
axiom t' : T
axiom et : Id T t t'
axiom g : Qr ((x : C t) → A) (_ ↦ v .fst)
def G ≔ refl ((y : T) ↦ Qr ((x : C y) → A) (_ ↦ v .fst)) et
echo G .trr g

axiom h : Qr (Id P v v) (refl v)
echo refl ((y : P) ↦ Qr (Id P y y) (refl y)) e .trr h .fst

{` The other order: transport along e in an identity type of q-instantiations. `}
axiom b' : Qr P v'
axiom b1 : Qr P v
axiom b1' : Qr P v'
axiom c : Id (Qr P v) b b1
axiom f0 : refl (Qr P) e b b'
axiom f1 : refl (Qr P) e b1 b1'
echo refl ((x : P) ↦ Id (Qr P x)) e f0 f1 .trr c .fst
echo refl ((x : P) ↦ Id (Qr P x)) e f0 f1 .liftr c .snd
