option parametric p (rel, Br) ≔ 2

` Parameters become cubes of variables
def W (A : Type) : Type ≔ data [
| in. (a : A)
| seg.p. (a0 : A.0) (a1 : A.1) (a2 : A.2 a0 a1)
  : W⁽ᵖ⁾ A.2 (in. a0) (in. a1) ]

about W

def map (A B : Type) (f : A → B) (w : W A) : W B ≔ match w [
| in. a ↦ in. (f a)
| seg.p. a0 a1 a2 ↦ seg. (f.0 a0) (f.1 a1) (f.2 a2) ]

about map

axiom A0 : Type

axiom A1 : Type

axiom A2 : Br Type A0 A1

axiom a0 : A0

axiom a1 : A1

axiom a2 : A2 a0 a1

def over (x0 : W A0) (x1 : W A1) (x2 : W⁽ᵖ⁾ A2 x0 x1) : Type ≔ match x2 [
| in. a ⤇ A2 a.0 a.1
| seg.1. a0 a1 a2 ↦ A2 a0 a1
| seg.p. a0 a1 a2 ⤇ rel A2 a2.0 a2.1 ]

echo over (in. a0) (in. a1) (seg. a0 a1 a2)

` Indices
def V : Type → Type ≔ data [
| in. (A : Type) (a : A) : V A
| seg.p. (A : Type) (a : A) : V⁽ᵖ⁾ (rel A) (in. A a) (in. A a) ]

about V

def out (A : Type) (v : V A) : A ≔ match v [
| in. A a ↦ a
| seg.p. A a ↦ rel a ]

echo out⁽ᵖ⁾ (rel A0) (seg. A0 a0 : V⁽ᵖ⁾ (rel A0) (in. A0 a0) (in. A0 a0))

` Recursion, including in the boundary
def Tr (A : Type) : Type ≔ data [
| in. (a : A)
| eq.p. (x0 : Tr A.0) (x1 : Tr A.1) : Tr⁽ᵖ⁾ A.2 x0 x1 ]

axiom B : Type

axiom prop : (x0 x1 : B) → Br B x0 x1

def trrec (A : Type) (f : A → B) (t : Tr A) : B ≔ match t [
| in. a ↦ f a
| eq.p. x0 x1 ↦ prop (trrec A.0 f.0 x0) (trrec A.1 f.1 x1) ]

axiom k0 : A0 → B

axiom b0 : A0

echo rel trrec (rel A0) (rel k0) (eq. (in. a0) (in. b0) : Tr⁽ᵖ⁾ (rel A0) (in. a0) (in. b0))
