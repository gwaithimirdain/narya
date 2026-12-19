option dtt

{` Transport along e in the d-instantiations of types in display type theory, whose direction d is external, which needs the template compiled in its mode theory.  Degeneracies in d apply only to closed terms, so the families are given by constants. `}
axiom A : Type
def P : Type ≔ sig (fst : A, snd : A)
axiom v : P
axiom v' : P
axiom e : Id P v v'
axiom b : P⁽ᵈ⁾ v
def F ≔ refl ((x : P) ↦ P⁽ᵈ⁾ x) e
echo F .trr b .fst
echo F .liftr b .snd
echo F .trl (F .trr b) .fst

axiom T : Type
axiom C : T → Type
def PiT (y : T) : Type ≔ (x : C y) → A
axiom t : T
axiom t' : T
axiom et : Id T t t'
axiom td : T⁽ᵈ⁾ t
axiom td' : T⁽ᵈ⁾ t'
axiom etd : refl ((y : T) ↦ T⁽ᵈ⁾ y) et td td'
axiom f : PiT t
axiom g : PiT⁽ᵈ⁾ td f
axiom f' : PiT t'
axiom ef : refl PiT et f f'
def G ≔ refl ((y : T) (yd : T⁽ᵈ⁾ y) (h : PiT y) ↦ PiT⁽ᵈ⁾ yd h) et etd ef
echo G .trr g
axiom c : C t'
axiom cd : C⁽ᵈ⁾ td' c
echo G .trr g cd

def IdP (y : P) : Type ≔ Id P y y
axiom h : IdP⁽ᵈ⁾ b (refl v)
axiom b' : P⁽ᵈ⁾ v'
axiom eb : refl ((x : P) ↦ P⁽ᵈ⁾ x) e b b'
echo refl ((y : P) (yd : P⁽ᵈ⁾ y) ↦ IdP⁽ᵈ⁾ yd (refl y)) e eb .trr h .fst

axiom b1 : P⁽ᵈ⁾ v
axiom b1' : P⁽ᵈ⁾ v'
axiom cc : Id (P⁽ᵈ⁾ v) b b1
axiom f0 : refl ((x : P) ↦ P⁽ᵈ⁾ x) e b b'
axiom f1 : refl ((x : P) ↦ P⁽ᵈ⁾ x) e b1 b1'
echo refl ((x : P) ↦ Id (P⁽ᵈ⁾ x)) e f0 f1 .trr cc .fst
