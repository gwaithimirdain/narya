option parametric p (rel, Br) ≔ 2
option modal ≔ spatial (discrete ≔ p)

` In the discrete spatial mode theory, the left adjoint ♭ is *nonparametric*: it
` filters away the (single) parametric/reflexivity direction.  So a ♭-modal field
` "disappears" at any dimension it filters nontrivially — it cannot be projected
` there, and must be omitted from (not supplied in) a tuple/comatch at that
` dimension.

def N : Type ≔ data [ zero. | suc. (_ : N) ]

def C : Type ≔ codata [ (x :♭| _) .fld : N ]

def c : C ≔ [ .fld ↦ suc. zero. ]

def c2 : C ≔ [ .fld ↦ suc. (suc. zero.) ]

` At dimension 0 the field is present: it projects and computes as usual.
def p : N ≔ (c :♭| _) .fld

def p_test : Br N p (suc. zero.) ≔ rel (suc. zero.)

` An ordinary (non-modal, identity-adjunction) field never disappears.
def D : Type ≔ codata [ y .snd : N ]

def d : D ≔ [ .snd ↦ zero. ]

` At dimension 1 the ♭-field disappears, so a comatch/tuple for a 1-dimensional
` element of C must OMIT it: the empty comatch suffices.
def cc : Br C c c2 ≔ [ ]

` The same for records, whose bridge types additionally have eta.
def ♯ (A : Type) : Type ≔ sig #(transparent positional) (
  (_ :♭| _) .♯ : A )

axiom A : Type

axiom a0 : ♯ A

axiom a1 : ♯ A

def a2 : Br (♯ A) a0 a1 ≔ ()

axiom a20 : Br (♯ A) a0 a1

axiom a21 : Br (♯ A) a0 a1

` Because [Br (♯ A) a0 a1] is a record with no fields, any two of its elements are *definitionally* equal.
def a22 : Br (Br (♯ A) a0 a1) a20 a21 ≔ rel _

` A record with a ♭-field and an ordinary field.
def M : Type ≔ sig ( (x :♭| _) .a : N, y .b : N )

` Degenerating a tuple, or evaluating one at a higher dimension, drops the ♭-field, which disappears there.
def rel_var (x : M) : Br M x x ≔ rel x
