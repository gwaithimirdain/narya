option parametric p (rel, Br) ≔ 2

def Gel (A B : Type) (R : A → B → Type) : Br Type A B ≔ sig (
  a .ungel : R a.0 a.1 )

{` When the faces of the boundary of the discriminee are faces of the same cube variable, the new variables for the fields can't be inserted between them and the discriminee in the context.  So they are rebound to the faces of a new cube of variables, named after the cube variable, which comes before the new variables for the fields. `}
axiom P : (X : Type) → X → Type

def T (X : Type) : Type ≔ (x : X) → P X x

axiom A : Type

axiom B : Type

axiom R : A → B → Type

axiom f0 : T A

axiom f1 : T B

def hole : rel T (Gel A B R) f0 f1 ≔ x ⤇ match x.2 [ (ungel ≔ r) ↦ ? ]

axiom h
  : (a : A) (b : B) (r : R a b) → rel P (Gel A B R) {a} {b} (ungel ≔ r) (f0 a)
      (f1 b)

def cube : rel T (Gel A B R) f0 f1 ≔ x ⤇ match x.2 [ (ungel ≔ r) ↦ h x.0 x.1 r ]

axiom a : A

axiom b : B

axiom r : R a b

echo cube {a} {b} (ungel ≔ r)

{` The faces of the new cube can depend on each other. `}
def square (g : rel T (Gel A B R) f0 f1) : Br (rel T (Gel A B R) f0 f1) g g
  ≔ x ⤇ match x.22 [ (r,) ↦ ? ]

{` Only the faces of the cube below the discriminee are rebound; the others stay where they are. `}
def edge (g : rel T (Gel A B R) f0 f1) : Br (rel T (Gel A B R) f0 f1) g g
  ≔ x ⤇ match x.20 [ (r,) ↦ ? ]

{` A later split's boundary can contain the tuple that an earlier split rebound a face to. `}
def edges (g : rel T (Gel A B R) f0 f1) : Br (rel T (Gel A B R) f0 f1) g g
  ≔ x ⤇ match x.20 [
  | (r0,) ↦ match x.21 [ (r1,) ↦ match x.22 [ (r2,) ↦ ? ] ]]

{` After such a split, a face of the cube variable that was rebound is let-bound to a face of the new cube, but a match against it still refines. `}
def bool : Type ≔ data [ true. | false. ]

def U (X : Type) : Type ≔ X → X

def later (R : bool → bool → Type)
  : rel U (Gel bool bool R) (u ↦ u) (v ↦ v)
  ≔ x ⤇ match x.2 [ (ungel ≔ s) ↦ match x.0 [ true. ↦ ? | false. ↦ ? ] ]

{` If the cube variable is shadowed, so is the new cube. `}
def shadowed : rel T (Gel A B R) f0 f1
  ≔ x ⤇ match x.2 [ (ungel ≔ r) ↦ let x : Type ≔ A in ? ]

{` A degenerated context, such as that of the type of a higher field, displays the degenerated new cube in the same way. `}
def degenerated : rel T (Gel A B R) f0 f1
  ≔ x ⤇ match x.2 [
  | (ungel ≔ r) ↦ let C : Type ≔ codata [ y .root.p : ? ] in h x.0 x.1 r ]
