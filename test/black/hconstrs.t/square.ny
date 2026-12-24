option parametric p (rel, Br) ≔ 2

def T : Type ≔ data [
| pt.
| a.p. : Br T pt. pt.
| b.p. : Br T pt. pt.
| s.pp. : T⁽ᵖᵖ⁾ {pt.} {pt.} a. {pt.} {pt.} a. b. b. ]

about T

def t : T⁽ᵖᵖ⁾ {pt.} {pt.} a. {pt.} {pt.} a. b. b. ≔ s.12.

def t' : T⁽ᵖᵖ⁾ {pt.} {pt.} b. {pt.} {pt.} b. a. a. ≔ s.21.

echo sym t

def swap (x : T) : T ≔ match x [
| pt. ↦ pt.
| a.p. ↦ b.
| b.p. ↦ a.
| s.pp. ↦ s.21. ]

echo swap⁽ᵖᵖ⁾ t

echo swap⁽ᵖᵖ⁾ (sym t)

echo swap⁽ᵖᵖᵖ⁾ t⁽¹ᵖ²⁾
