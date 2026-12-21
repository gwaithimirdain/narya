option parametric p (rel, Br) ≔ 2

{` The "amazing right adjoint" can only be defined for closed types. `}
axiom A : Type

def √A : Type ≔ codata [ x .root.p : A ]

{` If we have an equality in √A, we can project out an element of A.  This is the counit of the adjunction Br ⊣ √. `}
axiom s0 : √A
axiom s1 : √A
axiom s2 : Br √A s0 s1
echo s2 .root.1

{` We can leave off the suffix if it's the identity (1, 12, etc.) `}
echo s2 .root

{` At higher dimensions, if we have a square in √A, we can project out *two* elements of A, according to the two directions of the square. `}
axiom s00 : √A
axiom s01 : √A
axiom s10 : √A
axiom s11 : √A
axiom s02 : Br √A s00 s01
axiom s12 : Br √A s10 s11
axiom s20 : Br √A s00 s10
axiom s21 : Br √A s01 s11
axiom s22 : √A⁽ᵖᵖ⁾ s02 s12 s20 s21
{` The two are related by symmetrizing the square. `}
echo s22 .root.1
echo s22 .root.2

{` We can also take the fields of rel s2. `}
echo rel s2 .root.1
echo rel s2 .root.2
echo rel (s2 .root.1)

{` Since sym fixes rel-rel, the two fields of rel-rel s0 are the same. `}
echo rel (rel s0) .root.1
echo rel (rel s0) .root.2


{` To define an element of √, we specify the value for the higher field in a degenerated context. `}
axiom B : Type
axiom f (y0 y1 : B) (y2 : Br B y0 y1) : A

def √f (b : B) : √A ≔ [ .root.p ↦ f b.0 b.1 b.2 ]

axiom b0 : B
axiom b1 : B
axiom b2 : Br B b0 b1

{` When we have this element sufficiently degenerated, we can project out its field(s) and get the value we supplied, applied to the correct arguments. `}
echo rel √f b2 .root.1

{` And similarly at the next dimension. `}
axiom t00 : B
axiom t01 : B
axiom t10 : B
axiom t11 : B
axiom t02 : Br B t00 t01
axiom t12 : Br B t10 t11
axiom t20 : Br B t00 t10
axiom t21 : Br B t01 t11
axiom t22 : Br (Br B) t02 t12 t20 t21

echo √f⁽ᵖᵖ⁾ t22 .root.2
echo √f⁽ᵖᵖ⁾ t22 .root.1

{` We can also see that sym fixes rel-rel on a non-neutral element. `}
axiom a : A
def √a : √A ≔ [ .root.p ↦ a ]
echo rel √a .root.1
echo rel (rel √a) .root.1
echo rel (rel √a) .root.2

{` We can also define elements of degenerate versions of √A, as higher coinductive types in their own right.  In this case we have to give a value for the "actual" field that has appeared, as well as the higher field that is now further degenerated. `}

def s2' : Br √A (√f b0) (√f b1) ≔ [
| .root.p ↦ rel f b2 b2 (sym (rel b2))
| .root.1 ↦ a]

{` Only the version that's already fully instantiated can be directly projected out. `}
echo s2' .root.1

{` The other one only comes into play when we degenerate. `}
echo rel s2' .root.2
echo rel s2' .root.1

{` One way to define the unit of the adjunction Br ⊣ √ is to wrap up Br and its endpoints in a sig. `}
def ID (X : Type) : Type ≔ sig ( x0 : X, x1 : X, x2 : Br X x0 x1 )

def √IDA : Type ≔ codata [ x .root.p : ID A ]

def η (a : A) : √IDA ≔ [ .root.p ↦ (a.0, a.1, a.2) ]

axiom a0 : A
axiom a1 : A
axiom a2 : Br A a0 a1

{` The pieces of this are what we put in.  (A triangle identity) `}
echo rel η a2 .root.1 .x0
echo rel η a2 .root.1 .x1
echo rel η a2 .root.1 .x2

{` Higher-dimensional versions `}
axiom u0 : √IDA
axiom u1 : √IDA
axiom u2 : Br √IDA u0 u1
echo u2 .root.1

def u2' : Br √IDA u0 u1 ≔ [ .root.1 ↦ ? | .root.p ↦ ? ]

axiom u00 : √IDA
axiom u01 : √IDA
axiom u02 : Br √IDA u00 u01
axiom u10 : √IDA
axiom u11 : √IDA
axiom u12 : Br √IDA u10 u11
axiom u20 : Br √IDA u00 u10
axiom u21 : Br √IDA u01 u11

axiom u22 : Br (Br √IDA) u02 u12 u20 u21
echo u22 .root.1
echo u22 .root.2

def u22' : Br (Br √IDA) u02 u12 u20 u21 ≔ [
| .root.1 ↦ ?
| .root.2 ↦ ?
| .root.p ↦ ?]
