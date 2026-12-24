option parametric p (rel, Br) ≔ 0

def J (A : Type) : Type ≔ data [
| zero. (_ : A)
| seg.p. (a : A.0 .) : J⁽ᵖ⁾ A.0 .
| pt.p. : J⁽ᵖ⁾ A.0 . ]

about J

def f (A : Type) (x : J A) : J A ≔ match x [
| zero. a ↦ zero. a
| seg.p. a ↦ seg. a
| pt.p. ↦ pt. ]

axiom B : Type

axiom b : Br B .

axiom b0 : B

echo f⁽ᵖ⁾ (rel B) (seg. b : J⁽ᵖ⁾ (rel B) .)

echo rel f (rel B) (rel (zero. b0 : J B))

echo f⁽ᵖᵖ⁾ B⁽ᵖᵖ⁾ (rel (seg. b : J⁽ᵖ⁾ (rel B) .))

echo f⁽ᵖᵖ⁾ B⁽ᵖᵖ⁾ (sym (rel (seg. b : J⁽ᵖ⁾ (rel B) .)))
