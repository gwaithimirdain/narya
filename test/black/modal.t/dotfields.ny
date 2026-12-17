option parametric p (rel, Br) ≔ 2
and modal ≔ spatial (discrete ≔ p)

def N : Type ≔ data [ zero. | suc. (_ : N) ]

axiom A : Type
axiom B : Type
axiom C : Type

def S : Type ≔ sig ( x .a : A, (x :♭| S) .b : B, x .c : C )

axiom a0 : A
axiom a1 : A
axiom a2 : Br A a0 a1
axiom b0 : B
axiom b1 : B
axiom c0 : C
axiom c1 : C
axiom c2 : Br C c0 c1

` An unlabeled component after a disappearing field must be labeled, or the disappearing field must be given as a dot.
def s1 : Br S (a0, b0, c0) (a1, b1, c1) ≔ (a2, c ≔ c2)
def s2 : Br S (a0, b0, c0) (a1, b1, c1) ≔ (a2, {` before `} . {` after `}, c2)
def s3 : Br S (a0, b0, c0) (a1, b1, c1) ≔ (a2, b ≔ ` line
  ., c2)
def s4 : Br S (a0, b0, c0) (a1, b1, c1) ≔ (c ≔ c2, a2)

` A trailing disappearing field can be omitted.
def T : Type ≔ sig ( x .a : A, (x :♭| T) .b : B )
def t1 : Br T (a0, b0) (a1, b1) ≔ (a2,)
def t2 : Br T (a0, b0) (a1, b1) ≔ (a2, .)

` Comatches can also give a dot for a disappearing method.
def Q : Type ≔ codata [ (x :♭| _) .h : B | x .t : C ]
axiom q0 : Q
axiom q1 : Q
axiom qt : Br C (q0 .t) (q1 .t)
def k : Br Q q0 q1 ≔ [ .h ↦ {` gone `} . | .t ↦ qt ]

` Tuple patterns work the same way.
def l1 (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ let (x, . ` dot
  , z) ≔ u in z
def l2 (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ let (x, b ≔ {` dot `} ., z) ≔ u in z

` So do tuple patterns in matches.
def m1 (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, . ` dot
  , z) ↦ z ]
def m2 (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, b ≔ {` dot `} ., z) ↦ z ]
def m3 (u : Br S (a0, b0, c0) (a1, b1, c1)) (n : N) : Br C c0 c1 ≔ match u, n [
| (x, ., z), zero. ↦ z
| (x, ., z), suc. _ ↦ z ]
def m4 (v : Br T (a0, b0) (a1, b1)) : Br A a0 a1 ≔ match v [ (x,) ↦ x ]
def m5 (v : Br T (a0, b0) (a1, b1)) : Br A a0 a1 ≔ match v [ (x, .) ↦ x ]
