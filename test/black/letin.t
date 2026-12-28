Testing let-bindings

  $ cat >pre.ny <<EOF
  > axiom A:Type
  > axiom a0:A
  > axiom a1:A
  > axiom a2: Id A a0 a1
  > axiom B : A → Type
  > axiom b : B a0
  > axiom f : (x:A) → B x → B x
  > EOF

  $ narya -source-only -v pre.ny -e "def a0' : A := let id ≔ ((x ↦ x) : A → A) in id a0" -e "def test : Id A a0 a0' := refl a0"
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0000]
   ￮ constant a0' defined
  
   ￫ info[I0000]
   ￮ constant test defined
  

  $ narya -source-only -v pre.ny -e "def a0' : A := let id : A → A ≔ x ↦ x in id a0" -e "def test : Id A a0 a0' := refl a0"
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0000]
   ￮ constant a0' defined
  
   ￫ info[I0000]
   ￮ constant test defined
  

It matters what the variable is bound to:

  $ narya -source-only -v pre.ny -e "def a0' : A := let id : A → A ≔ x ↦ a1 in id a0" -e "def untest : Id A a0 a0' := refl a0"
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0000]
   ￮ constant a0' defined
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def untest : Id A a0 a0' := refl a0
     ^ term synthesized type
         Id A a0 a0
       but is being checked against type
         Id A a0 a1
       unequal head constants:
         a0
       does not equal
         a1
  
  [1]

Ap on let:

  $ narya -source-only -v pre.ny -e "def a2' := refl ((y ↦ let id : A → A ≔ x ↦ x in id y) : A → A) a2" -e "def test : Id (Id A a0 a1) a2 a2' := refl a2"
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0000]
   ￮ constant a2' defined
  
   ￫ info[I0000]
   ￮ constant test defined
  

Let affects typechecking:

  $ narya -source-only -v pre.ny -e "def b' : B a0 := let x ≔ a0 in f x b" -e "def untest : B a0 ≔ ((x ↦ f x b) : A → B a0) a0"
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0000]
   ￮ constant b' defined
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def untest : B a0 ≔ ((x ↦ f x b) : A → B a0) a0
     ^ term synthesized type
         B a0
       but is being checked against type
         B x
       unequal head terms:
         a0
       does not equal
         x
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def untest : B a0 ≔ ((x ↦ f x b) : A → B a0) a0
     ^ term synthesized type
         B x
       but is being checked against type
         B a0
       unequal head terms:
         x
       does not equal
         a0
  
  [1]

Let can check in addition to synthesize:

  $ narya -source-only -v pre.ny -e "def aconst : A → A ≔ let x ≔ a0 in y ↦ x"
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0000]
   ￮ constant aconst defined
  

Let is allowed in case trees:

  $ narya -source-only -v pre.ny -e "def atree : A → A ≔ let x ≔ a0 in y ↦ y" -e "echo atree"
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0000]
   ￮ constant atree defined
  
  atree
    : A → A
  

Let can contain case trees:

  $ cat >letcase.ny <<EOF
  > option modal ≔ spatial
  > def bool : Type := data [ true. | false. ]
  > axiom u : bool
  > EOF

  $ narya -source-only -v letcase.ny -e 'def not : bool -> bool := x |-> let n : bool := match x [ true. |-> false. | false. |-> true. ] in n' -e 'echo not true.' -e 'echo not false.' -e 'echo not u'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0001]
   ￮ axiom u assumed
  
   ￫ info[I0000]
   ￮ constant not defined
  
  false.
    : bool
  
  true.
    : bool
  
  let only ⋯ in not._n
    : bool
  

  $ narya -source-only -v letcase.ny -e 'def not : bool -> bool := x |-> let n : bool -> bool := y |-> match y [ true. |-> false. | false. |-> true. ] in n x' -e 'echo not true.' -e 'echo not false.' -e 'echo not u'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0001]
   ￮ axiom u assumed
  
   ￫ info[I0000]
   ￮ constant not defined
  
  false.
    : bool
  
  true.
    : bool
  
  (let only ⋯ in not._n) u
    : bool
  

Synthesizing matches don't need to be annotated

  $ narya -source-only -v letcase.ny -e 'def not : bool -> bool := x |-> let n := match x [ true. |-> (false. : bool) | false. |-> true. ] in n' -e 'echo not true.' -e 'echo not false.' -e 'echo not u'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0001]
   ￮ axiom u assumed
  
   ￫ hint[E1101]
   ￭ command-line exec string
   1 | def not : bool -> bool := x |-> let n := match x [ true. |-> (false. : bool) | false. |-> true. ] in n
     ^ match will not refine the goal or context (match in synthesizing position)
  
   ￫ info[I0000]
   ￮ constant not defined
  
  false.
    : bool
  
  true.
    : bool
  
  let only ⋯ in not._n
    : bool
  

Either branch can synthesize:

  $ narya -source-only -v letcase.ny -e 'def not : bool -> bool := x |-> let n := match x [ true. |-> false. | false. |-> (true. : bool) ] in n' -e 'echo not true.' -e 'echo not false.' -e 'echo not u'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0001]
   ￮ axiom u assumed
  
   ￫ hint[E1101]
   ￭ command-line exec string
   1 | def not : bool -> bool := x |-> let n := match x [ true. |-> false. | false. |-> (true. : bool) ] in n
     ^ match will not refine the goal or context (match in synthesizing position)
  
   ￫ info[I0000]
   ￮ constant not defined
  
  false.
    : bool
  
  true.
    : bool
  
  let only ⋯ in not._n
    : bool
  

Let doesn't make a case tree unless it needs to:

  $ cat >letnocase.ny <<EOF
  > def prod (A B : Type) : Type := sig (fst : A, snd : B)
  > def foo : prod (Type -> Type) Type := ( fst := X |-> X, snd := Type )
  > echo foo
  > def foo' : prod (Type -> Type) Type := let z : prod (Type -> Type) Type := ( fst := X |-> X, snd := Type ) in z
  > echo foo'
  > EOF

  $ narya -v letnocase.ny
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant foo defined
  
  foo
    : prod (Type → Type) Type
  
   ￫ info[I0000]
   ￮ constant foo' defined
  
  (fst ≔ X ↦ X, snd ≔ Type)
    : prod (Type → Type) Type
  

Matches outside case trees can be implicitly wrapped in a let-binding:

  $ narya -source-only -v letcase.ny -e 'def not (b : bool) : bool ≔ ((x ↦ x) : bool → bool) (match b [ true. ↦ false. | false. ↦ true. ])' -e 'echo not true.' -e 'echo not false.' -e 'echo not u'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0001]
   ￮ axiom u assumed
  
   ￫ hint[H0403]
   ￭ command-line exec string
   1 | def not (b : bool) : bool ≔ ((x ↦ x) : bool → bool) (match b [ true. ↦ false. | false. ↦ true. ])
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant not defined
  
  false.
    : bool
  
  true.
    : bool
  
  let only b ≔ ⋯ in
  (match #(gen) b [ false. ↦ true. | true. ↦ false. ] : bool)
    : bool
  

Pattern-matching lambdas can be used in arbitrary places:

  $ narya -v - <<EOF
  > def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]
  > def square (f : ℕ → ℕ) : ℕ → ℕ ≔ x ↦ f (f x)
  > def squaredec : ℕ → ℕ ≔ square [ zero. ↦ zero. | suc. n ↦ n ]
  > echo squaredec 4
  > echo squaredec 1
  > axiom n : ℕ
  > echo squaredec n
  > EOF
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant square defined
  
   ￫ hint[H0403]
   ￭ stdin
   3 | def squaredec : ℕ → ℕ ≔ square [ zero. ↦ zero. | suc. n ↦ n ]
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant squaredec defined
  
  2
    : ℕ
  
  0
    : ℕ
  
   ￫ info[I0001]
   ￮ axiom n assumed
  
  let only 𝑥 ≔ ⋯ in (match #(gen) 𝑥 [ suc. n ↦ n | zero. ↦ 0 ] : ℕ)
    : ℕ
  

Matches in definitions of datatypes

  $ narya -v - <<EOF
  > def Bool : Type ≔ data [ true. | false. ]
  > def Foo (b : Bool) : Type ≔ data [ foo. (_ : match b [ true. ↦ Bool | false. ↦ Bool ]) ]
  > def f : Foo true. ≔ foo. false.
  > EOF
   ￫ info[I0000]
   ￮ constant Bool defined
  
   ￫ hint[H0403]
   ￭ stdin
   2 | def Foo (b : Bool) : Type ≔ data [ foo. (_ : match b [ true. ↦ Bool | false. ↦ Bool ]) ]
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant Foo defined
  
   ￫ info[I0000]
   ￮ constant f defined
  

Matches in non-toplevel definitions of datatype

  $ narya -v - <<EOF
  > def Bool : Type ≔ data [ true. | false. ]
  > def prod (A B : Type) : Type ≔ sig (fst : A, snd : B)
  > def Foo (b : Bool) : Type ≔ prod Bool (data [ foo. (_ : match b [ true. ↦ Bool | false. ↦ Bool ]) ])
  > def f : Foo true. ≔ (true., foo. false.)
  > EOF
   ￫ info[I0000]
   ￮ constant Bool defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ hint[H0403]
   ￭ stdin
   3 | def Foo (b : Bool) : Type ≔ prod Bool (data [ foo. (_ : match b [ true. ↦ Bool | false. ↦ Bool ]) ])
     ^ data encountered outside case tree, wrapping in implicit let-binding
  
   ￫ hint[H0403]
   ￭ stdin
   3 | def Foo (b : Bool) : Type ≔ prod Bool (data [ foo. (_ : match b [ true. ↦ Bool | false. ↦ Bool ]) ])
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant Foo defined
  
   ￫ info[I0000]
   ￮ constant f defined
  


In a hole, a let-bound variable whose value is its metavariable is displayed as that variable, including in the values of later let-bound variables.

  $ narya -v letcase.ny -e 'def J (A : Type) (a : A) : A → Type ≔ data [ rfl. : J A a a ]' -e 'def t (b : bool) : bool ≔ let not : bool → bool ≔ [ true. ↦ false. | false. ↦ true. ] in let y : bool ≔ not b in ((x p ↦ true.) : (x : bool) → J bool (not x) y → bool) b ?'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0001]
   ￮ axiom u assumed
  
   ￫ info[I0000]
   ￮ constant J defined
  
   ￫ info[I0000]
   ￮ constant t defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     b : bool
     not ≔ t._not : bool → bool
     y ≔ not b : bool
     ----------------------------------------------------------------------
     J bool (not b) (not b)
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

This also works for a modal let-bound variable used with a key.

  $ narya -v letcase.ny -e 'def J (A : Type) (a : A) : A → Type ≔ data [ rfl. : J A a a ]' -e 'def t (b : bool) : bool ≔ let not :♭| bool → bool ≔ [ true. ↦ false. | false. ↦ true. ] in ((p ↦ true.) : J bool (not b) b → bool) ?'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0001]
   ￮ axiom u assumed
  
   ￫ info[I0000]
   ￮ constant J defined
  
   ￫ info[I0000]
   ￮ constant t defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     b : bool
     not ≔ t._not :♭| bool → bool
     ----------------------------------------------------------------------
     J bool (not b) b
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

A let-bound variable can be degenerated, as in the context of a higher codatatype field.

  $ narya -e 'option parametric p (rel, Br) ≔ 2' -v -e 'def t4 (A : Type) (a : A) : Type ≔ let b : A ≔ a in codata [ x .f.p : ? ]'
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0000]
   ￮ constant t4 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A.0 : Type
     A.1 : Type
     A.2 : Type⁽ᵖ⁾ A.0 A.1
     a.0 : A.0
     a.1 : A.1
     a.2 : A.2 a.0 a.1
     b.0 ≔ a.0 : A.0
     b.1 ≔ a.1 : A.1
     b.2 ≔ a.2 : A.2 a.0 a.1
     x.0 : t4 A.0 a.0
     x.1 : t4 A.1 a.1
     x.2 : t4⁽ᵖ⁾ A.2 a.2 x.0 x.1
     ----------------------------------------------------------------------
     Type
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

The variable of a let-binding can have parameters, like a def.

  $ cat >params.ny <<EOF
  > def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]
  > def plus (m n : ℕ) : ℕ ≔ match n [ zero. ↦ m | suc. n ↦ suc. (plus m n) ]
  > EOF

  $ narya params.ny -e 'echo let double (x : ℕ) : ℕ ≔ plus x x in double 3' -e 'echo let f (x y : ℕ) (z : ℕ) : ℕ ≔ plus x (suc. z) in f 1 2 3' -e 'echo let id (X : Type) (x : X) : X ≔ x in id ℕ 4' -e 'echo let r (x : ℕ) : Id ℕ x x ≔ refl x in r 2' -e 'echo let k (_ : ℕ) (x _ : ℕ) : ℕ ≔ x in k 1 2 3'
  6
    : ℕ
  
  5
    : ℕ
  
  4
    : ℕ
  
  refl 2
    : ℕ⁽ᵉ⁾ 2 2
  
  2
    : ℕ
  

The type can be omitted, or a placeholder, if the value synthesizes.

  $ narya params.ny -e 'echo let f (x y : ℕ) ≔ plus x y in f 1 2' -e 'echo let f (X : Type) (x y : X) : _ ≔ x in f ℕ 1 2'
  3
    : ℕ
  
  1
    : ℕ
  

  $ narya params.ny -e 'echo let f (x : ℕ) ≔ (y ↦ y) in f 1 2'
   ￫ error[E0400]
   ￭ command-line exec string
   1 | echo let f (x : ℕ) ≔ (y ↦ y) in f 1 2
     ^ non-synthesizing term in synthesizing position (value of let)
  
  [1]

If it doesn't, the error is located at the value, not including the parameters.

  $ cat >nonsynth.ny <<EOF
  > axiom A : Type
  > axiom a : A
  > echo let f (x : A) ≔
  >   (y ↦ y) in a
  > EOF

  $ narya nonsynth.ny
   ￫ error[E0400]
   ￭ $TESTCASE_ROOT/nonsynth.ny
   4 |   (y ↦ y) in a
     ^ non-synthesizing term in synthesizing position (value of let)
  
  [1]

The value can be a case tree.

  $ narya params.ny -e 'echo let pred (n : ℕ) : ℕ ≔ match n [ zero. ↦ zero. | suc. n ↦ n ] in pred 7'
  6
    : ℕ
  

Parameters shadow outer variables and earlier parameters, and the variable itself is not in scope in its value.

  $ narya params.ny -e 'def f (x : ℕ) : ℕ ≔ let f (x : ℕ) (x : ℕ) : ℕ ≔ suc. x in f x 7' -e 'echo f 1' -e 'def g (f : ℕ) : ℕ ≔ let f (x : ℕ) : ℕ ≔ plus f x in f 3' -e 'echo g 2'
  8
    : ℕ
  
  5
    : ℕ
  

A binding with parameters is elaborated to the same term as the corresponding function type and abstraction.

  $ narya params.ny -e 'def f : ℕ ≔ let g (x y : ℕ) : ℕ ≔ plus x y in g 1 2' -e 'about f'
  let g ≔ x y ↦ plus x y in g 1 2
    : ℕ
  

  $ narya params.ny -e 'def f : ℕ ≔ let g : (x y : ℕ) → ℕ ≔ x y ↦ plus x y in g 1 2' -e 'about f'
  let g ≔ x y ↦ plus x y in g 1 2
    : ℕ
  

  $ narya params.ny -e 'def f (z : ℕ) : ℕ ≔ let g (x y : ℕ) : ℕ ≔ ? in g z z' >short.out 2>&1
  [1]

  $ narya params.ny -e 'def f (z : ℕ) : ℕ ≔ let g : (x y : ℕ) → ℕ ≔ x y ↦ ? in g z z' >long.out 2>&1
  [1]

  $ diff short.out long.out

The parameters can have modalities, but the variable can't have both parameters and a modality.

  $ narya -e 'option modal ≔ spatial' -e 'def f (A B :♭| Type) (a :♭| A) (b : B) : A ≔ let fst (x :♭| A) (y : B) : A ≔ x in fst a b' -e 'def g (A :♭| Type) (a :♭| A) : A ≔ let id (x :♭| A) ≔ x in id a'

  $ narya -e 'option modal ≔ spatial' -e 'def f (A :♭| Type) (a : A) : A ≔ let id :♭| (x : A) → A ≔ x ↦ x in id a' -e 'def g (A :♭| Type) (a : A) : A ≔ let id (x : A) :♭| A ≔ x in id a'
   ￫ error[E0213]
   ￭ command-line exec string
   1 | def g (A :♭| Type) (a : A) : A ≔ let id (x : A) :♭| A ≔ x in id a
     ^ a modal let-binding cannot use parameter syntax; instead bind an abstraction at a function-type
  
  [1]

  $ narya -e 'option modal ≔ spatial' -e 'def g (A :♭| Type) (a : A) : A ≔ let _ (x : A) :♭♯| A ≔ x in a'
   ￫ error[E0213]
   ￭ command-line exec string
   1 | def g (A :♭| Type) (a : A) : A ≔ let _ (x : A) :♭♯| A ≔ x in a
     ^ a modal let-binding cannot use parameter syntax; instead bind an abstraction at a function-type
  
  [1]

Other errors are also reported, with the modality annotating the variable.

  $ cat >modalparams.ny <<EOF
  > option modal ≔ spatial
  > def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]
  > def f (a : ℕ) : ℕ ≔
  >   let f (x : ℕ) :♭| ℕ ≔ a in
  >   f Type
  > def g : ℕ ≔
  >   let f (x : ℕ) :♭| _ ≔ y in
  >   z
  > EOF

  $ narya modalparams.ny
   ￫ error[E0213]
   ￭ $TESTCASE_ROOT/modalparams.ny
   4 |   let f (x : ℕ) :♭| ℕ ≔ a in
     ^ a modal let-binding cannot use parameter syntax; instead bind an abstraction at a function-type
  
   ￫ error[E1705]
   ￭ $TESTCASE_ROOT/modalparams.ny
   4 |   let f (x : ℕ) :♭| ℕ ≔ a in
     ^ use of id variable behind ♭ lock requires a key
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/modalparams.ny
   5 |   f Type
     ^ term synthesized type
         Type
       but is being checked against type
         ℕ
       unequal head terms:
         Type
       does not equal
         ℕ
  
   ￫ error[E0213]
   ￭ $TESTCASE_ROOT/modalparams.ny
   7 |   let f (x : ℕ) :♭| _ ≔ y in
     ^ a modal let-binding cannot use parameter syntax; instead bind an abstraction at a function-type
  
   ￫ error[E0300]
   ￭ $TESTCASE_ROOT/modalparams.ny
   7 |   let f (x : ℕ) :♭| _ ≔ y in
     ^ unbound variable: y
  
   ￫ error[E0300]
   ￭ $TESTCASE_ROOT/modalparams.ny
   8 |   z
     ^ unbound variable: z
  
  [1]

A tuple pattern can't have parameters, and all parameters must have types and be explicit.

  $ narya params.ny -e 'echo let (x, y) (z : ℕ) : ℕ ≔ z in 0'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo let (x, y) (z : ℕ) : ℕ ≔ z in 0
     ^ parse error: invalid variable
  
  [1]

  $ narya params.ny -e 'echo let f x : ℕ ≔ x in 0'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo let f x : ℕ ≔ x in 0
     ^ parse error: invalid variable
  
  [1]

  $ narya params.ny -e 'echo let f {x : ℕ} : ℕ ≔ x in 0'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo let f {x : ℕ} : ℕ ≔ x in 0
     ^ parse error: invalid let-binding parameter
  
  [1]

  $ narya params.ny -e 'echo let f ((x) : ℕ) : ℕ ≔ x in 0'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo let f ((x) : ℕ) : ℕ ≔ x in 0
     ^ parse error: invalid let-binding parameter variables
  
  [1]

  $ narya params.ny -e 'echo let f (x.y : ℕ) : ℕ ≔ 0 in 0'
   ￫ error[E0202]
   ￭ command-line exec string
   1 | echo let f (x.y : ℕ) : ℕ ≔ 0 in 0
     ^ invalid local variable name: x.y
  
  [1]
