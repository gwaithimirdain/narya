option parametric p (rel, Br) ≔ 2

def I : Type ≔ data [ zero. | one. | seg.p. : Br I zero. one. ]

` Applying the constructor
def s1
  : I⁽ᵖᵖ⁾ {zero.} {zero.} (rel (zero. : I)) {one.} {one.} (rel (one. : I))
      seg. seg.
  ≔ seg.1.

def s2
  : I⁽ᵖᵖ⁾ {zero.} {one.} seg. {zero.} {one.} seg. (rel (zero. : I))
      (rel (one. : I))
  ≔ seg.2.

echo rel (seg. : Br I zero. one.)

echo sym s1

echo sym s2

` Matching at dimension zero
def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ]

echo rel f (seg. : Br I zero. one.)

echo f⁽ᵖᵖ⁾ s1

echo f⁽ᵖᵖ⁾ s2

` The branches are checked in the order the constructors were declared
def f' (x : I) : I ≔ match x [ seg.p. ↦ seg. | one. ↦ one. | zero. ↦ zero. ]

echo rel f' (seg. : Br I zero. one.)

` Matching at dimension one
def id2 (x0 x1 : I) (x2 : Br I x0 x1) : Br I x0 x1 ≔ match x2 [
| zero. ⤇ zero.
| one. ⤇ one.
| seg.1. ⤇ seg.
| seg.p. ⤇ seg.2. ]

echo rel id2 (rel (zero. : I)) (rel (one. : I)) s1

echo rel id2 (seg. : Br I zero. one.) (seg. : Br I zero. one.) s2

echo id2⁽ᵖᵖ⁾ s1 s1 s1⁽ᵖ¹²⁾

echo id2⁽ᵖᵖ⁾ s2 s2 s2⁽ᵖ¹²⁾

echo id2⁽ᵖᵖ⁾ (zero. : I)⁽ᵖᵖ⁾ (one. : I)⁽ᵖᵖ⁾ (rel s1)

` Matching at dimension two, including swapping the dimensions
def id3 (x00 x01 : I) (x02 : Br I x00 x01) (x10 x11 : I)
  (x12 : Br I x10 x11) (x20 : Br I x00 x10) (x21 : Br I x01 x11)
  (x22 : I⁽ᵖᵖ⁾ {x00} {x01} x02 {x10} {x11} x12 x20 x21)
  : I⁽ᵖᵖ⁾ {x00} {x10} x20 {x01} {x11} x21 x02 x12
  ≔ match x22 [
| zero. ⤇ zero.
| one. ⤇ one.
| seg.1. ⤇ seg.2.
| seg.2. ⤇ seg.1.
| seg.p. ⤇ x22.2⁽²¹³⁾ ]

` A dependent match into a family that computes on the constructor
def Bool : Type ≔ data [ true. | false. ]

def Gel (A B : Type) (R : A → B → Type) : Br Type A B ≔ sig (
  x .ungel : R x.0 x.1 )

def R (a : I) (b : Bool) : Type ≔ I

def fam (x : I) : Type ≔ match x [
| zero. ↦ I
| one. ↦ Bool
| seg.p. ↦ Gel I Bool R ]

echo rel fam (seg. : Br I zero. one.)

def sec (x : I) : fam x ≔ match x [
| zero. ↦ zero.
| one. ↦ true.
| seg.p. ↦ (one.,) ]

echo rel sec (seg. : Br I zero. one.) .ungel

` Matching on something that isn't a variable, without and with a motive
def g (x : I) : I ≔ match f x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ]

echo rel g (seg. : Br I zero. one.)

def h (x : I) : fam (f x) ≔ match f x return y ↦ fam y [
| zero. ↦ zero.
| one. ↦ true.
| seg.p. ↦ (one.,) ]

echo rel h (seg. : Br I zero. one.) .ungel

` A notation for a higher constructor, in the abbreviated form
notation "S" ≔ seg.

echo (S : Br I zero. one.)
