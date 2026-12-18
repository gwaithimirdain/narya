option parametric w (wk, Wk) ≔ 0
{` Transport along e in the w-instantiations of a record type, a function type and an identity type, which needs the fibrancy of w-instantiated types. `}
axiom A : Type
def P : Type ≔ sig (fst : A, snd : A)
axiom v : P
axiom v' : P
axiom e : Id P v v'
axiom b : Wk P .
def F ≔ refl ((x : P) ↦ Wk P .) e
echo F .trr b .fst
echo F .liftr b .snd
echo F .trl (F .trr b) .fst

axiom T : Type
axiom C : T → Type
axiom t : T
axiom t' : T
axiom et : Id T t t'
axiom g : Wk ((x : C t) → A) .
def G ≔ refl ((y : T) ↦ Wk ((x : C y) → A) .) et
echo G .trr g

axiom h : Wk (Id P v v) .
echo refl ((y : P) ↦ Wk (Id P y y) .) e .trr h .fst
