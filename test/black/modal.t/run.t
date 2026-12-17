  $ narya -v box.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ coreflector
  
   ￫ info[I0000]
   ￮ constant f defined
  
   ￫ info[I0000]
   ￮ constant ♭ defined
  
   ￫ info[I0000]
   ￮ constant ♭map defined
  
   ￫ info[I0000]
   ￮ constant ε defined
  
   ￫ info[I0000]
   ￮ constant △ defined
  
   ￫ info[I0000]
   ￮ constant ♭ε∘△ defined
  
   ￫ info[I0000]
   ￮ constant ε♭∘△ defined
  

  $ narya box.ny -e "def g (A : Type) (x : A) : A := f A x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def g (A : Type) (x : A) : A := f A x
     ^ use of id variable behind ♭ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def g (A : Type) (x : A) : A := f A x
     ^ use of id variable behind ♭ lock requires a key
  
  [1]

  $ narya box.ny -e "def η (A :♭| Type) (x : A) : ♭ A := ♭. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def η (A :♭| Type) (x : A) : ♭ A := ♭. x
     ^ use of id variable behind ♭ lock requires a key
  
  [1]

  $ narya -v functor.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ functor
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ○map defined
  
   ￫ info[I0000]
   ￮ constant Id○ defined
  
   ￫ info[I0000]
   ￮ constant refl_circ defined
  
   ￫ info[I0000]
   ￮ constant to_Id defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/functor.ny
   28 |            match u0, u1 [ ○. x0, ○. x1 ↦ ○ (Id A x0 x1) ] [
      ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant from_Id defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/functor.ny
   37 |            match u0, u1 [
   38 |            | ○. x0, ○. x1 ↦
   39 |                Id (Id (○ A) (○. x0) (○. x1))
   40 |                  (to_Id A x0 x1 (from_Id A x0 x1 u2)) u2] [
      ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant to_from_id defined
  
   ￫ info[I0000]
   ￮ constant from_to_Id defined
  


  $ narya -v reflector.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ reflector
  
   ￫ info[I0000]
   ￮ constant ♯ defined
  
   ￫ info[I0000]
   ￮ constant ♯map defined
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0000]
   ￮ constant η defined
  
   ￫ info[I0000]
   ￮ constant ηη defined
  


Unlike the coreflector, the reflector has no counit, so a ♯-locked variable cannot be used directly at its unlocked type.

  $ narya reflector.ny -e "def ε (A :♯| Type) (x :♯| A) : A := x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def ε (A :♯| Type) (x :♯| A) : A := x
     ^ use of ♯ variable behind id lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def ε (A :♯| Type) (x :♯| A) : A := x
     ^ use of ♯ variable behind id lock requires a key
  
  [1]


  $ narya -v spatial.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant f defined
  
   ￫ info[I0000]
   ￮ constant sharp defined
  
   ￫ info[I0000]
   ￮ constant wsh defined
  
   ￫ info[I0000]
   ￮ constant counit defined
  
   ￫ info[I0000]
   ￮ constant unit defined
  
   ￫ info[I0000]
   ￮ constant wu defined
  


The reflector ♯ has no counit of its own, unlike the coreflector ♭.

  $ narya spatial.ny -e "def ε (A :♯| Type) (x :♯| A) : A := x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def ε (A :♯| Type) (x :♯| A) : A := x
     ^ use of ♯ variable behind id lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def ε (A :♯| Type) (x :♯| A) : A := x
     ^ use of ♯ variable behind id lock requires a key
  
  [1]


The coreflector ♭ has no unit of its own, unlike the reflector ♯.

  $ narya spatial.ny -e "def wfl (x : Type) : (data [ flat. (_ :♭| Type) ]) := flat. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def wfl (x : Type) : (data [ flat. (_ :♭| Type) ]) := flat. x
     ^ use of id variable behind ♭ lock requires a key
  
  [1]


The adjunction ♭ ⊣ ♯ only gives cells ♭∘♯ ⇒ id and id ⇒ ♯∘♭, not the other way around.

  $ narya spatial.ny -e "def nocounit (A :♯♭| Type) (x :♯♭| A) : A := x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def nocounit (A :♯♭| Type) (x :♯♭| A) : A := x
     ^ use of ♯♭ variable behind id lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def nocounit (A :♯♭| Type) (x :♯♭| A) : A := x
     ^ use of ♯♭ variable behind id lock requires a key
  
  [1]


  $ narya spatial.ny -e "def wu2 (x : Type) : (data [ unit2. (_ :♭♯| Type) ]) := unit2. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def wu2 (x : Type) : (data [ unit2. (_ :♭♯| Type) ]) := unit2. x
     ^ use of id variable behind ♭♯ lock requires a key
  
  [1]


A match against a variable refines the goal and the context by rebinding the
discriminee and the index variables of its datatype.  Rebinding a variable's
slot rebinds what its *unkeyed* uses evaluate to, so an index variable whose use
is keyed cannot be rebound: the value we would bind is available only at the
window's modality, not at the variable's own annotation.  Here the index of the
discriminee's type is a ♭-annotated variable used unmodally, hence keyed by the
counit of ♭, so the match falls back to a non-dependent one.

  $ narya -v -e 'option modal ≔ spatial def N : Type ≔ data [ zero. | suc. (_ : N) ]' -e 'def Vec (A : Type) : N → Type ≔ data [ nil. : Vec A zero. | cons. : (n : N) → A → Vec A n → Vec A (suc. n) ]' -e 'def len (n :♭| N) (v : Vec N n) : N ≔ match v [ nil. ↦ zero. | cons. k x w ↦ suc. k ]'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant Vec defined
  
   ￫ hint[E1101]
   ￭ command-line exec string
   1 | def len (n :♭| N) (v : Vec N n) : N ≔ match v [ nil. ↦ zero. | cons. k x w ↦ suc. k ]
     ^ match will not refine the goal or context (index variable is keyed): n
  
   ￫ info[I0000]
   ￮ constant len defined
  

That it really is a non-dependent match is visible in the goal: a motive that
depends on the index is not refined, so the branch bodies fail to check against
it.

  $ narya -e 'option modal ≔ spatial def N : Type ≔ data [ zero. | suc. (_ : N) ]' -e 'def Vec (A : Type) : N → Type ≔ data [ nil. : Vec A zero. | cons. : (n : N) → A → Vec A n → Vec A (suc. n) ]' -e 'def P : N → Type ≔ [ zero. ↦ N | suc. _ ↦ N ]' -e 'def f (n :♭| N) (v : Vec N n) : P n ≔ match v [ nil. ↦ zero. | cons. k x w ↦ suc. k ]'
   ￫ error[E1000]
   ￭ command-line exec string
   1 | def f (n :♭| N) (v : Vec N n) : P n ≔ match v [ nil. ↦ zero. | cons. k x w ↦ suc. k ]
     ^ non-datatype P n has no constructor named zero
  
   ￫ error[E1000]
   ￭ command-line exec string
   1 | def f (n :♭| N) (v : Vec N n) : P n ≔ match v [ nil. ↦ zero. | cons. k x w ↦ suc. k ]
     ^ non-datatype P n has no constructor named suc
  
  [1]

With the same index variable unkeyed, the match refines as usual.

  $ narya -e 'option modal ≔ spatial def N : Type ≔ data [ zero. | suc. (_ : N) ]' -e 'def Vec (A : Type) : N → Type ≔ data [ nil. : Vec A zero. | cons. : (n : N) → A → Vec A n → Vec A (suc. n) ]' -e 'def P : N → Type ≔ [ zero. ↦ N | suc. _ ↦ N ]' -e 'def f (n : N) (v : Vec N n) : P n ≔ match v [ nil. ↦ zero. | cons. k x w ↦ suc. k ]'

A branch of a match may be omitted if one of its pattern variables belongs to an empty type, since then the branch can never be reached.  But refuting such a variable is matching against it with no branches, so its modal annotation must be one that a match could use as a window.  A ♭-annotated variable can be matched against, since ♭ is transparent, so it can refute a branch:

  $ narya -e 'option modal ≔ spatial def N : Type ≔ data [ zero. | suc. (_ : N) ]' -e 'def Empty : Type ≔ data [ ]' -e 'def D : Type ≔ data [ c0. | c1. (_ :♭| Empty) ]' -e 'def g (x : D) : N ≔ match x [ c0. ↦ zero. ]'

But a ♯-annotated variable cannot be matched against, so it cannot refute a branch either: the constructor needs a clause, and a hint explains why the variable doesn't suffice.

  $ narya -v -e 'option modal ≔ spatial def N : Type ≔ data [ zero. | suc. (_ : N) ]' -e 'def Empty : Type ≔ data [ ]' -e 'def D : Type ≔ data [ c0. | c1. (_ :♯| Empty) ]' -e 'def g (x : D) : N ≔ match x [ c0. ↦ zero. ]'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant Empty defined
  
   ￫ info[I0000]
   ￮ constant D defined
  
   ￫ hint[E1102]
   ￭ command-line exec string
   1 | def g (x : D) : N ≔ match x [ c0. ↦ zero. ]
     ^ refutation window modality ♯ has transparency 'singleton', but at least 'nonrecursive' is required
  
   ￫ error[E1300]
   ￭ command-line exec string
   1 | def g (x : D) : N ≔ match x [ c0. ↦ zero. ]
     ^ missing match clause for constructor c1
  
  [1]

Modal fields of records and codata: a field parametrized by the sinister
modality ♭ (with right adjoint ♯) is checked, supplied, and projected behind
the corresponding locks.

  $ narya -v modalfields.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant C defined
  
   ￫ info[I0000]
   ￮ constant c defined
  
   ￫ info[I0000]
   ￮ constant p defined
  
   ￫ info[I0000]
   ￮ constant p_test defined
  
   ￫ info[I0000]
   ￮ constant proj defined
  
   ￫ info[I0000]
   ￮ constant proj_test defined
  
   ￫ info[I0000]
   ￮ constant R defined
  
   ￫ info[I0000]
   ￮ constant r defined
  
   ￫ info[I0000]
   ￮ constant eta defined
  
   ￫ info[I0000]
   ￮ constant D defined
  
   ￫ info[I0000]
   ￮ constant d defined
  
   ￫ info[I0000]
   ￮ constant d_test defined
  
   ￫ info[I0000]
   ￮ constant ♯ defined
  
   ￫ info[I0000]
   ￮ constant ♯_unit defined
  
   ￫ info[I0000]
   ￮ constant ♯_mult defined
  
   ￫ info[I0000]
   ￮ constant C2 defined
  
   ￫ info[I0000]
   ￮ constant c2 defined
  
   ￫ info[I0000]
   ￮ constant c2_test defined
  
   ￫ info[I0000]
   ￮ constant c2_snd defined
  
   ￫ info[I0000]
   ￮ constant projsnd defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant M_tuple defined
  
   ￫ info[I0000]
   ￮ constant M_eta defined
  
   ￫ info[I0000]
   ￮ constant C3 defined
  
   ￫ info[I0000]
   ￮ constant C3_comatch defined
  

A modal field projection computes on a comatch/tuple.

  $ narya modalfields.ny -e "echo p"
  1
    : N
  

A stuck modal projection prints with its locking annotation.

  $ narya modalfields.ny -e "axiom cc : C" -e "echo (cc :♭| _) .fld"
  (cc :♭| _) .fld
    : N
  

When the term being projected is a variable or a constant (possibly keyed), the
locking annotation can be omitted: it is inferred from the field in its type,
and then used as if it had been written.

  $ narya modalfields.ny -e "def p2 : N ≔ c .fld" -e "def p2_test : Id N p2 (suc. zero.) ≔ refl (suc. zero.)" -e "def proj2 (z :♭| C) : N ≔ z .fld" -e "def proj2_test : Id N (proj2 c) (suc. zero.) ≔ refl (suc. zero.)" -e "def pos (z :♭| C) : N ≔ z .0" -e "def let_proj (z :♭| C) : N ≔ let w :♭| C ≔ z in w .fld" -e "def M_tuple2 (u0 u1 : M) (u2 : Id M u0 u1) : Id M u0 u1 ≔ (a ≔ u2 .a, b ≔ u2 .b)" -e "def C3_comatch2 (u0 u1 : C3) (u2 : Id C3 u0 u1) : Id C3 u0 u1 ≔ [ .a ↦ u2 .a | .b ↦ u2 .b ]" -e "def cube : Id ((z :♭| C) → N) (z ↦ z .fld) (z ↦ z .fld) ≔ z ⤇ z.2 .fld" -e "def cube_face : Id ((z :♭| C) → N) (z ↦ z .fld) (z ↦ z .fld) ≔ z ⤇ let w : Id N (z.0 .fld) (z.1 .fld) ≔ z.2 .fld in w" -e "echo proj2" -e "echo (z ↦ z .fld) : (z :♭| C) → N"
  proj2
    : (z :♭| C) → N
  
  z ↦ (z :♭| _) .fld
    : (z :♭| C) → N
  

A variable that needs a unique key behind the inferred lock gets it as usual.

  $ narya modalfields.ny -e "def ♯_mult2 (A :♯| Type) (x : ♯ (♯ A)) : ♯ A ≔ (♯ ≔ (x .♯ :♭| _) .♯)" -e "echo ♯_mult2"
  ♯_mult2
    : (A :♯| Type) (x : ♯ (♯ A)) → ♯ A
  

But the inferred lock still has to be justified by a key: projecting a modal
field from a variable that can't be used behind its left adjoint is an error,
the same one as with an explicit annotation.

  $ narya modalfields.ny -e "def bad (z : C) : N ≔ z .fld"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (z : C) : N ≔ z .fld
     ^ use of id variable behind ♭ lock requires a key
  
  [1]

  $ narya modalfields.ny -e "def S : Type ≔ sig (a : C, b : Id N (a .fld) (a .fld))"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def S : Type ≔ sig (a : C, b : Id N (a .fld) (a .fld))
     ^ use of id variable behind ♭ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def S : Type ≔ sig (a : C, b : Id N (a .fld) (a .fld))
     ^ use of id variable behind ♭ lock requires a key
  
  [1]

  $ narya modalfields.ny -e "def ♯_counit (A :♯| Type) (x :♭| ♯ A) : A ≔ x .♯"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def ♯_counit (A :♯| Type) (x :♭| ♯ A) : A ≔ x .♯
     ^ use of ♯ variable behind ♭♯ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def ♯_counit (A :♯| Type) (x :♭| ♯ A) : A ≔ x .♯
     ^ use of ♯ variable behind id lock requires a key
  
  [1]

If the type of the variable has no such field, the projection is checked with
the identity modality, giving the same errors as before.

  $ narya modalfields.ny -e "def bad (n :♭| N) : N ≔ n .fld"
   ￫ error[E0800]
   ￭ command-line exec string
   1 | def bad (n :♭| N) : N ≔ n .fld
     ^ term n has no field named fld
  
  [1]

  $ narya modalfields.ny -e "def bad (z :♭| D) : N ≔ z .fld"
   ￫ error[E0800]
   ￭ command-line exec string
   1 | def bad (z :♭| D) : N ≔ z .fld
     ^ codata type D has no field named fld
  
  [1]

The annotation can't be inferred when the term being projected is anything
other than a variable or constant, such as another projection.

  $ narya modalfields.ny -e "def ♯_mult3 (A :♯| Type) (x : ♯ (♯ A)) : ♯ A ≔ (♯ ≔ (x .♯) .♯)"
   ￫ error[E1712]
   ￭ command-line exec string
   1 | def ♯_mult3 (A :♯| Type) (x : ♯ (♯ A)) : ♯ A ≔ (♯ ≔ (x .♯) .♯)
     ^ field ♯ is modal with left adjoint ♭, so projecting it from a term other than a variable or constant requires a locking annotation such as (_ : ♭ | _) .♯
  
  [1]

Projecting a modal field with the wrong locking modality is an error.

  $ narya modalfields.ny -e "def bad2 : N ≔ (c :♯| _) .fld"
   ￫ error[E1712]
   ￭ command-line exec string
   1 | def bad2 : N ≔ (c :♯| _) .fld
     ^ field fld is modal with left adjoint ♭, but was projected with locking modality ♯
  
  [1]

The type of a modal field is checked in a context that is first locked by the
right adjoint and then extended by the self variable, annotated by the left
adjoint.

  $ narya -v -e "option modal ≔ spatial def C3 (A :♯| Type) : Type ≔ codata [ (x :♭| _) .fld : ? ]"
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant C3 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A :♯| Type (locked: ♯)
     x :♭| C3 A
     ----------------------------------------------------------------------
     Type
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

"about" on a modal codatatype or record displays each field with the locking
annotation on the self-variable that declares it, and its type in the context
locked by the right adjoint.  A record with a modal field must use the
self-variable syntax, since the field-variable syntax "sig (a : …)" has nowhere
to put the annotation; an ordinary non-modal field is unaffected.

  $ narya modalfields.ny -e "about C" -e "about R" -e "about D"
  codata [
  | (x :♭| _) .fld : N ]
    : Type
  
  sig (
    (x :♭| _) .fst : N )
    : Type
  
  codata [
  | y .snd : N ]
    : Type
  




A comatch or tuple for a modal field displays as usual: only the declaration and
the projection carry the locking annotation.

  $ narya modalfields.ny -e "about c" -e "about r"
  [ .fld ↦ 1 ]
    : C
  
  (fst ≔ 0)
    : R
  

Projections are displayed with the modal annotation.

  $ narya modalfields.ny -e "about p"
  (c :♭| _) .fld
    : N
  


A *degeneracy* of a modal codatatype is displayed the same way, with the
locking annotation on the self-variable cube: each field's type is instantiated
at the projections of that field from the faces of the self-variable, which
carry the same annotation.

  $ narya modalfields.ny -e "about (refl C)" -e "about (refl R)"
  codata⁽ᵉ⁾ [
  | (x :♭| _) .fld : N⁽ᵉ⁾ ((x.0 :♭| _) .fld) ((x.1 :♭| _) .fld) ]
    : Type⁽ᵉ⁾ C C
  
  sig⁽ᵉ⁾ (
    (x :♭| _) .fst : N⁽ᵉ⁾ ((x.0 :♭| _) .fst) ((x.1 :♭| _) .fst) )
    : Type⁽ᵉ⁾ R R
  



A field can only be parametrized by a sinister (left adjoint) modality; ♯ is
not sinister.

  $ narya -e "option modal ≔ spatial def Bad : Type ≔ codata [ | (x :♯| _) .f : Type ]"
   ￫ error[E1711]
   ￭ command-line exec string
   1 | option modal ≔ spatial def Bad : Type ≔ codata [ | (x :♯| _) .f : Type ]
     ^ modal field annotation ♯ is not sinister
  
  [1]

In the discrete spatial mode theory, ♭ is nonparametric, so a ♭-modal field
disappears at dimensions it filters (the reflexivity/parametric direction).

  $ narya -v discretefields.ny -e 'echo a2'
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ spatial (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant C defined
  
   ￫ info[I0000]
   ￮ constant c defined
  
   ￫ info[I0000]
   ￮ constant c2 defined
  
   ￫ info[I0000]
   ￮ constant p defined
  
   ￫ info[I0000]
   ￮ constant p_test defined
  
   ￫ info[I0000]
   ￮ constant D defined
  
   ￫ info[I0000]
   ￮ constant d defined
  
   ￫ info[I0000]
   ￮ constant cc defined
  
   ￫ info[I0000]
   ￮ constant ♯ defined
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0000]
   ￮ constant a2 defined
  
   ￫ info[I0001]
   ￮ axiom a20 assumed
  
   ￫ info[I0001]
   ￮ axiom a21 assumed
  
   ￫ info[I0000]
   ￮ constant a22 defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant rel_var defined
  
  ()
    : ♯⁽ᵖ⁾ (Br A) (_ ≔ (a0 :♭| _) .♯) (_ ≔ (a1 :♭| _) .♯)
  

At dimension 0 the field projects and computes.

  $ narya discretefields.ny -e "echo p"
  1
    : N
  

Degenerating a stuck modal projection: the projected term stays at the filtered
dimension and the degeneracy is externalized (here as refl), printing
faithfully and round-tripping.

  $ narya discretefields.ny -e "axiom z : C" -e "echo rel ((z :♭| _) .fld)"
  rel ((z :♭| _) .fld)
    : N⁽ᵖ⁾ ((z :♭| _) .fld) ((z :♭| _) .fld)
  

A two-dimensional degeneracy prints with the superscript notation.

  $ narya discretefields.ny -e "axiom z : C" -e "echo sym (rel (rel ((z :♭| _) .fld)))"
  ((z :♭| _) .fld)⁽ᵖᵖ⁾
    : N⁽ᵖᵖ⁾ (rel ((z :♭| _) .fld)) (rel ((z :♭| _) .fld))
        (rel ((z :♭| _) .fld)) (rel ((z :♭| _) .fld))
  

Projecting a disappeared field (from a 1-dimensional element) is an error.

  $ narya discretefields.ny -e "echo (rel c :♭| _) .fld"
   ￫ error[E1713]
   ￭ command-line exec string
   1 | echo (rel c :♭| _) .fld
     ^ field fld does not exist at this dimension: its modality ♭ is discrete there
  
  [1]

Supplying a disappeared field in a tuple/comatch is an error.

  $ narya discretefields.ny -e "def bad : Br C c c ≔ [ .fld ↦ rel (suc. zero.) ]"
   ￫ error[E1714]
   ￭ command-line exec string
   1 | def bad : Br C c c ≔ [ .fld ↦ rel (suc. zero.) ]
     ^ field fld must be omitted or given as '.' at this dimension: its modality ♭ is discrete there
  
  [1]

Unlabeled components of a tuple are assigned by position to disappearing fields too, so such a field must be given as a dot "." when unlabeled components follow it (but can be omitted otherwise).  Comatches and tuple patterns can also give a dot.  Unlabeled components after a disappearing field are displayed with their labels.  Dots and the comments around them are preserved by reformatting.

  $ cat dotfields.ny >dotfields2.ny

  $ narya dotfields2.ny -e 'about s1' -e 'about s2' -e 'about s3' -e 'about s4' -e 'about t2' -e 'about k' -e 'about l1' -e 'about l2' -e 'about m1' -e 'about m2' -e 'about m3' -e 'about m5'
  (a2, c ≔ c2)
    : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)
  
  (a2, c ≔ c2)
    : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)
  
  (a2, c ≔ c2)
    : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)
  
  (c ≔ c2, a2)
    : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)
  
  (_ ≔ a2)
    : T⁽ᵖ⁾ (a0, b0) (a1, b1)
  
  [ .t ↦ qt ]
    : Q⁽ᵖ⁾ q0 q1
  
  u ↦ let (x, c ≔ z) ≔ u in z
    : (u : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)) → Br C c0 c1
  
  u ↦ let (x, c ≔ z) ≔ u in z
    : (u : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)) → Br C c0 c1
  
  u ↦ match u [ (x, c ≔ z) ↦ z ]
    : (u : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)) → Br C c0 c1
  
  u ↦ match u [ (x, c ≔ z) ↦ z ]
    : (u : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)) → Br C c0 c1
  
  u n ↦ match u [ (x, c ≔ z) ↦ match n [ suc. 𝑥 ↦ z | zero. ↦ z ] ]
    : (u : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)) (n : N) → Br C c0 c1
  
  v ↦ match v [ (_ ≔ x) ↦ x ]
    : (v : T⁽ᵖ⁾ (a0, b0) (a1, b1)) → Br A a0 a1
  

  $ cat dotfields2.ny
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
  
  def s2 : Br S (a0, b0, c0) (a1, b1, c1) ≔ (
    a2, {` before `}
    . {` after `} ,
    c2)
  
  def s3 : Br S (a0, b0, c0) (a1, b1, c1) ≔ (
    a2,
    b
    ≔ ` line
    .,
    c2)
  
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
  def l1 (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔
    let (x,
         . ` dot
         ,
         z)
      ≔ u in
    z
  
  def l2 (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔
    let (x, b ≔ {` dot `} ., z) ≔ u in
    z
  
  ` So do tuple patterns in matches.
  def m1 (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [
  | (x,
     . ` dot
     ,
     z) ↦
    z]
  
  def m2 (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [
  | (x, b ≔ {` dot `} ., z) ↦ z]
  
  def m3 (u : Br S (a0, b0, c0) (a1, b1, c1)) (n : N) : Br C c0 c1
    ≔ match u, n [ (x, ., z), zero. ↦ z | (x, ., z), suc. _ ↦ z ]
  
  def m4 (v : Br T (a0, b0) (a1, b1)) : Br A a0 a1 ≔ match v [ (x,) ↦ x ]
  
  def m5 (v : Br T (a0, b0) (a1, b1)) : Br A a0 a1 ≔ match v [ (x, .) ↦ x ]

  $ cp dotfields2.ny dotfields3.ny

  $ narya dotfields3.ny

  $ diff dotfields2.ny dotfields3.ny

An unlabeled component assigned to a disappearing field is an error.

  $ narya dotfields.ny -e 'def e : Br S (a0, b0, c0) (a1, b1, c1) ≔ (a2, c2)'
   ￫ error[E1714]
   ￭ command-line exec string
   1 | def e : Br S (a0, b0, c0) (a1, b1, c1) ≔ (a2, c2)
     ^ unlabeled component assigned to field b, which doesn't exist at this dimension since its modality ♭ is discrete there: write '.' in its place, or label the following components
  
  [1]

  $ narya dotfields.ny -e 'def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ let (x, z) ≔ u in z'
   ￫ error[E1714]
   ￭ command-line exec string
   1 | def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ let (x, z) ≔ u in z
     ^ unlabeled component assigned to field b, which doesn't exist at this dimension since its modality ♭ is discrete there: write '.' in its place, or label the following components
  
  [1]

So is a dot for a field that doesn't disappear, or that doesn't exist.

  $ narya dotfields.ny -e 'def e : S ≔ (a0, ., c0)'
   ￫ error[E1718]
   ￭ command-line exec string
   1 | def e : S ≔ (a0, ., c0)
     ^ '.' given for field b, which is not modally filtered away at this dimension
  
  [1]

  $ narya dotfields.ny -e 'def e : Br S (a0, b0, c0) (a1, b1, c1) ≔ (a2, c ≔ .)'
   ￫ error[E1718]
   ￭ command-line exec string
   1 | def e : Br S (a0, b0, c0) (a1, b1, c1) ≔ (a2, c ≔ .)
     ^ '.' given for field c, which is not modally filtered away at this dimension
  
  [1]

  $ narya dotfields.ny -e 'def e : Br S (a0, b0, c0) (a1, b1, c1) ≔ (a2, ., c2, .)'
   ￫ error[E0903]
   ￭ command-line exec string
   1 | def e : Br S (a0, b0, c0) (a1, b1, c1) ≔ (a2, ., c2, .)
     ^ too many un-labeled fields in tuple
  
  [1]

  $ narya dotfields.ny -e 'def e : Br Q q0 q1 ≔ [ .h ↦ . | .t ↦ . ]'
   ￫ error[E1718]
   ￭ command-line exec string
   1 | def e : Br Q q0 q1 ≔ [ .h ↦ . | .t ↦ . ]
     ^ '.' given for field t, which is not modally filtered away at this dimension
  
  [1]

  $ narya dotfields.ny -e 'def e (u : S) : C ≔ let (x, ., z) ≔ u in z'
   ￫ error[E1718]
   ￭ command-line exec string
   1 | def e (u : S) : C ≔ let (x, ., z) ≔ u in z
     ^ '.' given for field b, which is not modally filtered away at this dimension
  
  [1]

The same rules apply to tuple patterns in matches.

  $ narya dotfields.ny -e 'def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, z) ↦ z ]'
   ￫ error[E1714]
   ￭ command-line exec string
   1 | def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, z) ↦ z ]
     ^ unlabeled component assigned to field b, which doesn't exist at this dimension since its modality ♭ is discrete there: write '.' in its place, or label the following components
  
  [1]

  $ narya dotfields.ny -e 'def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, b ≔ y, z) ↦ z ]'
   ￫ error[E1714]
   ￭ command-line exec string
   1 | def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, b ≔ y, z) ↦ z ]
     ^ field b must be omitted or given as '.' at this dimension: its modality ♭ is discrete there
  
  [1]

  $ narya dotfields.ny -e 'def e (u : S) : C ≔ match u [ (x, ., z) ↦ z ]'
   ￫ error[E1718]
   ￭ command-line exec string
   1 | def e (u : S) : C ≔ match u [ (x, ., z) ↦ z ]
     ^ '.' given for field b, which is not modally filtered away at this dimension
  
  [1]

  $ narya dotfields.ny -e 'def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, c ≔ ., .) ↦ c2 ]'
   ￫ error[E1718]
   ￭ command-line exec string
   1 | def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, c ≔ ., .) ↦ c2 ]
     ^ '.' given for field c, which is not modally filtered away at this dimension
  
  [1]

  $ narya dotfields.ny -e 'def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, ., z, .) ↦ z ]'
   ￫ error[E0908]
   ￭ command-line exec string
   1 | def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br C c0 c1 ≔ match u [ (x, ., z, .) ↦ z ]
     ^ too many un-labeled fields in tuple pattern
  
  [1]

  $ narya dotfields.ny -e 'def e (u : Br S (a0, b0, c0) (a1, b1, c1)) (n : N) : Br C c0 c1 ≔ match u, n [ (x, ., z), zero. ↦ z | (x, _, z), suc. _ ↦ z ]'
   ￫ error[E1306]
   ￭ command-line exec string
   1 | def e (u : Br S (a0, b0, c0) (a1, b1, c1)) (n : N) : Br C c0 c1 ≔ match u, n [ (x, ., z), zero. ↦ z | (x, _, z), suc. _ ↦ z ]
     ^ inconsistent patterns in match
  
  [1]

  $ narya -v dotfields.ny -e 'def e (u : Br S (a0, b0, c0) (a1, b1, c1)) : Br S (a0, b0, c0) (a1, b1, c1) ≔ match u [ (x, ., z) ↦ ? ]' 2>&1 | grep -v '^$' | tail -n 9
   ￮ hole ?0:
     
     x : Br A a0 a1
     z : Br C c0 c1
     u ≔ (x, c ≔ z) : S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)
     ----------------------------------------------------------------------
     S⁽ᵖ⁾ (a0, b0, c0) (a1, b1, c1)
   ￫ error[E3002]
   ￮ command-line exec string contains open holes

An ordinary (non-modal) field never disappears: it projects at any dimension.

  $ narya discretefields.ny -e "echo (rel d) .snd"
  rel 0
    : N⁽ᵖ⁾ 0 0
  

Degenerating a tuple, or evaluating one at a higher dimension, drops a ♭-field, since it disappears there.

  $ narya discretefields.ny -e "echo rel_var (zero., zero.)" -e "echo rel ((zero., zero.) : M)" -e "echo rel (rel ((zero., zero.) : M))"
  (b ≔ rel 0)
    : M⁽ᵖ⁾ (0, 0) (0, 0)
  
  (b ≔ rel 0)
    : M⁽ᵖ⁾ (0, 0) (0, 0)
  
  (b ≔ 0⁽ᵖᵖ⁾)
    : M⁽ᵖᵖ⁾ {(0, 0)} {(0, 0)} (b ≔ rel 0) {(0, 0)} {(0, 0)} (b ≔ rel 0)
        (b ≔ rel 0) (b ≔ rel 0)
  

A match inside the component of a modal field, lower or higher.

  $ narya -v fieldmatch.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ coreflection
  
   ￫ info[I0000]
   ￮ constant W defined
  
   ￫ info[I0000]
   ￮ constant □ defined
  
   ￫ info[I0000]
   ￮ constant t defined
  
   ￫ info[I0000]
   ￮ constant t_computes defined
  
   ￫ info[I0000]
   ￮ constant t' defined
  
   ￫ info[I0000]
   ￮ constant t'_computes defined
  
   ￫ info[I0000]
   ￮ constant t'' defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A :□| Type (locked: □)
     y : A
     d ≔ w. y : W A
     ----------------------------------------------------------------------
     W A
  
   ￫ error[E3002]
   ￮ file fieldmatch.ny contains open holes
  
  [1]

  $ narya -v higherfieldmatch.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant W defined
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant √ defined
  
   ￫ info[I0000]
   ￮ constant mk defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     a.0 :♯| A (locked: ♯)
     a.1 :♯| A (locked: ♯)
     a.2 :♯| Id A a.0 a.1 (locked: ♯)
     y : A
     d ≔ w. y : W A
     ----------------------------------------------------------------------
     W A
  
   ￫ error[E3002]
   ￮ file higherfieldmatch.ny contains open holes
  
  [1]

If a type is given in a modal field projection, it must be correct.

  $ narya -e "option modal ≔ coreflection def □ (A :□| Type) : Disc ≔ sig ((x :△| □ A) .□ : A)" -e "def unbox (A :△□| Type) (u :△| □ A) : A ≔ (u :△| Disc) .□"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def unbox (A :△□| Type) (u :△| □ A) : A ≔ (u :△| Disc) .□
     ^ term synthesized type
         □ A
       but is being checked against type
         Disc
       unequal head terms:
         □
       does not equal
         Disc
  
  [1]

And likewise in a record definition.

  $ narya -e "option modal ≔ coreflection def □ (A :□| Type) : Disc ≔ sig ((x :△| Disc) .□ : A)"
   ￫ error[E1508]
   ￭ command-line exec string
   1 | option modal ≔ coreflection def □ (A :□| Type) : Disc ≔ sig ((x :△| Disc) .□ : A)
     ^ invalid self variable type for field □: head must be current record
  
  [1]

  $ narya -e "option modal ≔ coreflection def □ (A :□| Type) : Disc ≔ sig ((x :△| □ Type) .□ : A)"
   ￫ error[E1508]
   ￭ command-line exec string
   1 | option modal ≔ coreflection def □ (A :□| Type) : Disc ≔ sig ((x :△| □ Type) .□ : A)
     ^ invalid self variable type for field □: unequal head terms: Type
       does not equal A
  
  [1]

Modal higher fields: a ♭-modal higher codatatype (the amazing right adjoint √
composed with ♭).  Since ♭ is parametric, it filters none of the field's
intrinsic dimensions, so projections work at all dimensions, keyed by the
adjunction counit.

  $ narya -v higherfields.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant √♭A defined
  
   ￫ info[I0001]
   ￮ axiom s0 assumed
  
   ￫ info[I0001]
   ￮ axiom s1 assumed
  
   ￫ info[I0001]
   ￮ axiom s2 assumed
  
  (s2 :♭| _) .root
    : A
  
  (s2 :♭| _) .root
    : A
  
   ￫ info[I0001]
   ￮ axiom s00 assumed
  
   ￫ info[I0001]
   ￮ axiom s01 assumed
  
   ￫ info[I0001]
   ￮ axiom s10 assumed
  
   ￫ info[I0001]
   ￮ axiom s11 assumed
  
   ￫ info[I0001]
   ￮ axiom s02 assumed
  
   ￫ info[I0001]
   ￮ axiom s12 assumed
  
   ￫ info[I0001]
   ￮ axiom s20 assumed
  
   ￫ info[I0001]
   ￮ axiom s21 assumed
  
   ￫ info[I0001]
   ￮ axiom s22 assumed
  
  (s22 :♭| _) .root.1
    : Id A ((s20 :♭| _) .root) ((s21 :♭| _) .root)
  
  (sym s22 :♭| _) .root.1
    : Id A ((s02 :♭| _) .root) ((s12 :♭| _) .root)
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0000]
   ￮ constant mk defined
  
  a
    : A
  
   ￫ info[I0000]
   ￮ constant mk_computes defined
  
   ￫ info[I0000]
   ￮ constant mk2 defined
  
   ￫ info[I0000]
   ￮ constant mk2_computes defined
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant C defined
  
   ￫ info[I0000]
   ￮ constant c defined
  
   ￫ info[I0000]
   ￮ constant cfst defined
  
   ￫ info[I0000]
   ￮ constant proot defined
  
   ￫ info[I0000]
   ￮ constant √♭A_comatch defined
  
   ￫ info[I0000]
   ￮ constant C_comatch defined
  

Supplying a component of a modal higher field in a comatch omitting its
suffix (or at a wrong dimension) is an error, as for ordinary higher fields.

  $ narya higherfields.ny -e "def bad : √♭A ≔ [ .root ↦ a ]"
  (s2 :♭| _) .root
    : A
  
  (s2 :♭| _) .root
    : A
  
  (s22 :♭| _) .root.1
    : Id A ((s20 :♭| _) .root) ((s21 :♭| _) .root)
  
  (sym s22 :♭| _) .root.1
    : Id A ((s02 :♭| _) .root) ((s12 :♭| _) .root)
  
  a
    : A
  
   ￫ error[E1402]
   ￭ command-line exec string
   1 | def bad : √♭A ≔ [ .root ↦ a ]
     ^ codata method 'root.e' missing in comatch
  
   ￫ error[E1403]
   ￭ command-line exec string
   1 | def bad : √♭A ≔ [ .root ↦ a ]
     ^ method 'root.' in comatch doesn't occur in codata type
  
  [1]

The type of a modal higher field is checked in a context that is degenerated by
the field's intrinsic dimension, then locked by the right adjoint, and only
then extended by the self variable, annotated by the left adjoint.

  $ narya -v -e "option modal ≔ spatial def √♭ (B :♯| Type) : Type ≔ codata [ (x :♭| _) .root.e : ? ]"
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant √♭ defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     B.0 :♯| Type (locked: ♯)
     B.1 :♯| Type (locked: ♯)
     B.2 :♯| Type⁽ᵉ⁾ B.0 B.1 (locked: ♯)
     x.0 :♭| √♭ B.0
     x.1 :♭| √♭ B.1
     x.2 :♭| √♭⁽ᵉ⁾ B.2 x.0 x.1
     ----------------------------------------------------------------------
     Type
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

The locking annotation of a modal higher field can also be omitted when
projecting from a variable or constant.

  $ narya higherfields.ny -e "echo s2 .root.1"
  (s2 :♭| _) .root
    : A
  
  (s2 :♭| _) .root
    : A
  
  (s22 :♭| _) .root.1
    : Id A ((s20 :♭| _) .root) ((s21 :♭| _) .root)
  
  (sym s22 :♭| _) .root.1
    : Id A ((s02 :♭| _) .root) ((s12 :♭| _) .root)
  
  a
    : A
  
  (s2 :♭| _) .root
    : A
  

"about" on a modal *higher* codatatype displays the field's declaration
instance ".root.e" with its locking annotation, as for a lower field, and a
comatch for it displays its components.  As for a lower modal field, a
degeneracy is displayed with the annotation on the self-variable cube, listing
each instance of the field.

  $ narya -e "option modal ≔ spatial axiom A : Type" -e "axiom a : A" -e "def √♭A : Type ≔ codata [ (x :♭| _) .root.e : A ]" -e "def mk : √♭A ≔ [ .root.e ↦ a ]" -e "about √♭A" -e "about mk" -e "about (refl √♭A)"
  codata [
  | (x :♭| _) .root.e : A ]
    : Type
  
  [ .root.e ↦ a ]
    : √♭A
  
  codata⁽ᵉ⁾ [
  | (x :♭| _) .root.e : Id A ((x.02 :♭| _) .root) ((x.12 :♭| _) .root)
  | (x :♭| _) .root.1 : A ]
    : Type⁽ᵉ⁾ √♭A √♭A
  




A second degeneracy displays all three instances of the field, each in a
context degenerated by its own remaining dimensions.

  $ narya -e "option modal ≔ spatial axiom A : Type" -e "def √♭A : Type ≔ codata [ (x :♭| _) .root.e : A ]" -e "about (refl (refl √♭A))"
  codata⁽ᵉᵉ⁾ [
  | (x :♭| _) .root.e
    : A⁽ᵉᵉ⁾ ((sym x.022 :♭| _) .root.1) ((sym x.122 :♭| _) .root.1)
        ((sym x.202 :♭| _) .root.1) ((sym x.212 :♭| _) .root.1)
  | (x :♭| _) .root.1 : Id A ((x.20 :♭| _) .root) ((x.21 :♭| _) .root)
  | (x :♭| _) .root.2 : Id A ((x.02 :♭| _) .root) ((x.12 :♭| _) .root) ]
    : Type⁽ᵉᵉ⁾ √♭A⁽ᵉ⁾ √♭A⁽ᵉ⁾ √♭A⁽ᵉ⁾ √♭A⁽ᵉ⁾
  

In the discrete spatial mode theory, ♭ is nonparametric, so it filters the
field's intrinsic dimensions; modal higher fields there are not yet supported.

  $ narya -e "option parametric d ≔ 1 and modal ≔ spatial (discrete ≔ d) axiom A : Type" -e "def R : Type ≔ codata [ (x :♭| _) .root.d : A ]"
   ￫ error[E0100]
   ￭ command-line exec string
   1 | def R : Type ≔ codata [ (x :♭| _) .root.d : A ]
     ^ unimplemented: nonparametric modal higher fields
  
  [1]
