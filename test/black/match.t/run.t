  $ narya -v matchterm.ny
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant plus defined
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant plus_is_1 defined
  
  true.
    : bool
  
  false.
    : bool
  
  true.
    : bool
  
  false.
    : bool
  
  false.
    : bool
  
   ￫ info[I0000]
   ￮ constant ⊥ defined
  
   ￫ info[I0000]
   ￮ constant contra defined
  
   ￫ hint[E1101]
   ￭ $TESTCASE_ROOT/matchterm.ny
   12 | def doublematch (n : ℕ) : bool ≔ match n [ zero. ↦ false. | suc. k ↦ match n [ zero. ↦ true. | suc. _ ↦ false. ]]
      ^ match will not refine the goal or context (discriminee is let-bound): n
  
   ￫ info[I0000]
   ￮ constant doublematch defined
  
   ￫ info[I0000]
   ￮ constant doublematch' defined
  
   ￫ info[I0000]
   ￮ constant doublematch'' defined
  
   ￫ info[I0000]
   ￮ constant contra' defined
  
   ￫ info[I0000]
   ￮ constant ⊤ defined
  
   ￫ info[I0000]
   ￮ constant zero_or_suc defined
  
   ￫ info[I0000]
   ￮ constant plus_zero_or_suc defined
  
   ￫ info[I0000]
   ￮ constant Vec defined
  
   ￫ info[I0000]
   ￮ constant idvec defined
  
   ￫ info[I0000]
   ￮ constant nil_or_cons defined
  
   ￫ info[I0000]
   ￮ constant idvec_nil_or_cons defined
  
   ￫ info[I0000]
   ￮ constant vec_is_nil defined
  
  true.
    : bool
  
   ￫ info[I0000]
   ￮ constant letvar defined
  

  $ narya -v multi.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant bool.and defined
  
  true.
    : bool
  
  false.
    : bool
  
   ￫ info[I0000]
   ￮ constant plus defined
  
   ￫ info[I0002]
   ￮ notation «_ + _» defined
  
   ￫ info[I0000]
   ￮ constant fib defined
  
  13
    : ℕ
  
  21
    : ℕ
  
   ￫ info[I0000]
   ￮ constant fib' defined
  
   ￫ info[I0000]
   ￮ constant fib'' defined
  
   ￫ info[I0000]
   ￮ constant even defined
  
   ￫ info[I0000]
   ￮ constant minus2 defined
  
  2
    : ℕ
  
   ￫ info[I0000]
   ￮ constant bothzero defined
  
  false.
    : bool
  
  false.
    : bool
  
  true.
    : bool
  
   ￫ info[I0000]
   ￮ constant ⊥ defined
  
   ￫ info[I0000]
   ￮ constant abort1 defined
  
   ￫ info[I0000]
   ￮ constant abort2 defined
  
   ￫ info[I0000]
   ￮ constant Gel defined
  
   ￫ info[I0000]
   ￮ constant ⊤ defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/multi.ny
   77 | def ⊤eq⊥ : Br Type ⊤ ⊥ ≔ Gel ⊤ ⊥ [ ]
      ^ matching lambda encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant ⊤eq⊥ defined
  
   ￫ info[I0000]
   ￮ constant foo defined
  
   ￫ info[I0000]
   ￮ constant one_not_even defined
  
   ￫ info[I0000]
   ￮ constant suc_even_not_even defined
  
   ￫ info[I0000]
   ￮ constant suc_even_not_even' defined
  
   ￫ info[I0000]
   ￮ constant sum defined
  
   ￫ info[I0000]
   ￮ constant sum⊥ defined
  
   ￫ info[I0000]
   ￮ constant sum⊥' defined
  
   ￫ info[I0001]
   ￮ axiom oops assumed
  
  sum⊥' Type (inr. oops)
    : Type
  
   ￫ info[I0000]
   ￮ constant sum⊥'' defined
  
   ￫ info[I0000]
   ￮ constant sum⊥''' defined
  
   ￫ info[I0000]
   ￮ constant is_zero defined
  
   ￫ info[I0000]
   ￮ constant is_zero_eq_zero defined
  
   ￫ info[I0000]
   ￮ constant is_zero_eq_zero' defined
  
   ￫ info[I0000]
   ￮ constant is_zero_eq_zero_rev defined
  
   ￫ info[I0000]
   ￮ constant is_zero_eq_zero_rev' defined
  
   ￫ info[I0000]
   ￮ constant bar defined
  
   ￫ info[I0000]
   ￮ constant bar' defined
  
   ￫ info[I0000]
   ￮ constant bar'' defined
  
   ￫ info[I0000]
   ￮ constant baz defined
  
   ￫ info[I0000]
   ￮ constant bazzz defined
  

A variable pattern doesn't match anything, so it can't be a cube abstraction, even if the discriminee is higher-dimensional

  $ narya -e 'def sum (A B : Type) : Type ≔ data [ left. (_ : A)| right. (_ : B) ]' -e 'def e (A B : Type) (u0 u1 : sum A B) (u2 : Id (sum A B) u0 u1) : Id (sum A B) u0 u1 ≔ match u2 [ q ⤇ q.2 ]'
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def e (A B : Type) (u0 u1 : sum A B) (u2 : Id (sum A B) u0 u1) : Id (sum A B) u0 u1 ≔ match u2 [ q ⤇ q.2 ]
     ^ cube abstraction not allowed for zero-dimensional match
  
  [1]

But a higher-dimensional match can follow a variable pattern in a multiple match or a matching lambda

  $ narya -v -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def sum (A B : Type) : Type ≔ data [ left. (_ : A)| right. (_ : B) ]' -e 'def e (x : bool) (A : Type) (u0 u1 : sum A A) (u2 : Id (sum A A) u0 u1) : A ≔ match x, u2 [ y, left. u ⤇ u.0 | y, right. u ⤇ u.1 ]' -e 'def e2 (A : Type) (u0 u1 : sum A A) : bool → Id (sum A A) u0 u1 → A ≔ [ y, left. u ⤇ u.0 | y, right. u ⤇ u.1 ]'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant sum defined
  
   ￫ info[I0000]
   ￮ constant e defined
  
   ￫ info[I0000]
   ￮ constant e2 defined
  

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def bool.and (x y : bool) : bool ≔ match x,y [ true. , true. ↦ true. | true. , false. ↦ false. | _ , false. ↦ false. ]'
   ￫ error[E1115]
   ￭ command-line exec string
   1 | def bool.and (x y : bool) : bool ≔ match x,y [ true. , true. ↦ true. | true. , false. ↦ false. | _ , false. ↦ false. ]
     ^ overlapping patterns in match
  
  [1]

  $ narya -e 'axiom A : Type axiom B : Type def AB : Type ≔ data [ left. (_:A) | right. (_:B) ]' -e 'def foo (x y : AB) : AB ≔ match x,y [ left. a, right. b ↦ left. a | left. a, left. b ↦ left. b | left. a, right. b ↦ left. a | right. b, _ ↦ right. b ]'
   ￫ error[E1109]
   ￭ command-line exec string
   1 | def foo (x y : AB) : AB ≔ match x,y [ left. a, right. b ↦ left. a | left. a, left. b ↦ left. b | left. a, right. b ↦ left. a | right. b, _ ↦ right. b ]
     ^ constructor right appears twice in match
  
  [1]

The branches of a matching abstraction overlap if they consist only of variables.

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo : bool → bool ≔ [ x ↦ x | y ↦ y ]'
   ￫ error[E1115]
   ￭ command-line exec string
   1 | def foo : bool → bool ≔ [ x ↦ x | y ↦ y ]
     ^ overlapping patterns in match
  
  [1]

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo : bool → bool → bool ≔ [ x, y ↦ x | _, z ↦ z ]'
   ￫ error[E1115]
   ￭ command-line exec string
   1 | def foo : bool → bool → bool ≔ [ x, y ↦ x | _, z ↦ z ]
     ^ overlapping patterns in match
  
  [1]

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo : bool → bool → bool ≔ [ true., y ↦ y | true., z ↦ z | false., _ ↦ true. ]'
   ￫ error[E1109]
   ￭ command-line exec string
   1 | def foo : bool → bool → bool ≔ [ true., y ↦ y | true., z ↦ z | false., _ ↦ true. ]
     ^ constructor true appears twice in match
  
  [1]

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def test (x y : bool) : bool ≔ match x,y [ true. , true. ↦ true. | false. ↦ false. ]'
   ￫ error[E1113]
   ￭ command-line exec string
   1 | def test (x y : bool) : bool ≔ match x,y [ true. , true. ↦ true. | false. ↦ false. ]
     ^ wrong number of patterns for match
  
  [1]

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def test (x y : bool) : bool ≔ match x,y [ true. , true. ↦ true. | true., false., false. ↦ false. ]'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | def test (x y : bool) : bool ≔ match x,y [ true. , true. ↦ true. | true., false., false. ↦ false. ]
     ^ parse error: invalid match pattern
  
  [1]

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def neg (x : bool) : bool ≔ match x [ true. ↦ false. | false. ↦ . ]'
   ￫ error[E1117]
   ￭ command-line exec string
   1 | def neg (x : bool) : bool ≔ match x [ true. ↦ false. | false. ↦ . ]
     ^ invalid refutation: no discriminee has an empty type
  
  [1]

  $ narya -v -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def ⊥ : Type ≔ data [ ]' -e 'def foo (x : ⊥) (y : bool) : ⊥ ≔ match x, y [ ]' -e 'def foo2 (x : ⊥) (y : bool) : ⊥ ≔ match y, x [ ]' -e 'def unit : Type := data [ star. ]' -e 'def foo3 (x : bool) (y : unit) : ⊥ ≔ match x, y [ ]'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant ⊥ defined
  
   ￫ info[I0000]
   ￮ constant foo defined
  
   ￫ info[I0000]
   ￮ constant foo2 defined
  
   ￫ info[I0000]
   ￮ constant unit defined
  
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def foo3 (x : bool) (y : unit) : ⊥ ≔ match x, y [ ]
     ^ missing match clause for constructor true
  
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def foo3 (x : bool) (y : unit) : ⊥ ≔ match x, y [ ]
     ^ missing match clause for constructor false
  
  [1]

A refutation only matches against a discriminee whose type is literally an empty datatype; it doesn't perform additional matches to expose a term of empty type.  But discriminees that aren't of empty type, or even of a datatype at all, are skipped over.

  $ narya -e 'def ⊥ : Type ≔ data [ ]' -e 'def ⊔ (A B : Type) : Type ≔ data [ inl. (_ : A) | inr. (_ : B) ]' -e 'def abort2 (A : Type) (u : ⊔ ⊥ ⊥) : A ≔ match u [ ]'
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def abort2 (A : Type) (u : ⊔ ⊥ ⊥) : A ≔ match u [ ]
     ^ missing match clause for constructor inl
  
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def abort2 (A : Type) (u : ⊔ ⊥ ⊥) : A ≔ match u [ ]
     ^ missing match clause for constructor inr
  
  [1]

  $ narya -v -e 'def ⊥ : Type ≔ data [ ]' -e 'def nd (A : Type) (f : A → A) (x : ⊥) : A ≔ match f, x [ ]'
   ￫ info[I0000]
   ￮ constant ⊥ defined
  
   ￫ info[I0000]
   ￮ constant nd defined
  

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo (x : bool) : bool ≔ match x [ true. ↦ false. | false. y ↦ true. ]'
   ￫ error[E1110]
   ￭ command-line exec string
   1 | def foo (x : bool) : bool ≔ match x [ true. ↦ false. | false. y ↦ true. ]
     ^ too many arguments to constructor false in match pattern (1 extra)
  
  [1]


  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo (x : bool) : bool ≔ match x [ true. ↦ false. | true. y ↦ true. ]'
   ￫ error[E1114]
   ￭ command-line exec string
   1 | def foo (x : bool) : bool ≔ match x [ true. ↦ false. | true. y ↦ true. ]
     ^ inconsistent patterns in match
  
  [1]

Most built-in notations can't be used in patterns.

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo (x : bool) : bool ≔ match x [ (y → z) ↦ x ]'
   ￫ error[E1119]
   ￭ command-line exec string
   1 | def foo (x : bool) : bool ≔ match x [ (y → z) ↦ x ]
     ^ notation can't be used in a pattern: arrow
  
  [1]

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo (x : bool) : bool ≔ match x [ (y : bool) ↦ x ]'
   ￫ error[E1119]
   ￭ command-line exec string
   1 | def foo (x : bool) : bool ≔ match x [ (y : bool) ↦ x ]
     ^ notation can't be used in a pattern: parenthesized ascription
  
  [1]

  $ narya -e 'def prod (A B : Type) : Type ≔ data [ pair. (_:A) (_:B) ]' -e 'def proj1 (A B C : Type) (u : prod (prod A B) C) : C ≔ match u [ pair. (pair. x x) x ↦ x ]'
   ￫ error[E1112]
   ￭ command-line exec string
   1 | def proj1 (A B C : Type) (u : prod (prod A B) C) : C ≔ match u [ pair. (pair. x x) x ↦ x ]
     ^ variable name 'x' used more than once in match patterns
  
  [1]

  $ narya -e 'def prod (A B : Type) : Type ≔ data [ pair. (_:A) (_:B) ]' -e 'def proj1 (A B : Type) (u : prod A B) : A ≔ match u return _ ↦ A [ pair. x x ↦ x ]'
   ￫ error[E1112]
   ￭ command-line exec string
   1 | def proj1 (A B : Type) (u : prod A B) : A ≔ match u return _ ↦ A [ pair. x x ↦ x ]
     ^ variable name 'x' used more than once in match patterns
  
  [1]

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo : bool → bool → bool ≔ [ ]'
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def foo : bool → bool → bool ≔ [ ]
     ^ missing match clause for constructor true
  
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def foo : bool → bool → bool ≔ [ ]
     ^ missing match clause for constructor false
  
  [1]

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo : Type → bool → bool ≔ [ ]'
   ￫ error[E1105]
   ￭ command-line exec string
   1 | def foo : Type → bool → bool ≔ [ ]
     ^ can't match on term belonging to non-datatype Type
  
  [1]

The discriminee of a match on a non-datatype doesn't have to be a variable.

  $ narya -e 'def bool : Type ≔ data [ true. | false. ]' -e 'def foo (f : bool → Type) : bool ≔ match f true. [ true. ↦ true. ]'
   ￫ error[E1105]
   ￭ command-line exec string
   1 | def foo (f : bool → Type) : bool ≔ match f true. [ true. ↦ true. ]
     ^ can't match on term belonging to non-datatype Type
  
  [1]

  $ narya -v -e 'def bool : Type ≔ data [ true. | false. ] def bool.not (x : bool) : bool ≔ match x [ true. ⤇ false. | false. ⤇ true.]'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def bool : Type ≔ data [ true. | false. ] def bool.not (x : bool) : bool ≔ match x [ true. ⤇ false. | false. ⤇ true.]
     ^ cube abstraction not allowed for zero-dimensional match
  
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def bool : Type ≔ data [ true. | false. ] def bool.not (x : bool) : bool ≔ match x [ true. ⤇ false. | false. ⤇ true.]
     ^ cube abstraction not allowed for zero-dimensional match
  
  [1]

  $ narya -v -e 'def bool : Type ≔ data [ true. | false. ] def bool.and (x y : bool) : bool ≔ match x, y [ true., true. ⤇ true. | true., false. ⤇ false. | false., true. ⤇ false. | false., false. ⤇ false.]'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def bool : Type ≔ data [ true. | false. ] def bool.and (x y : bool) : bool ≔ match x, y [ true., true. ⤇ true. | true., false. ⤇ false. | false., true. ⤇ false. | false., false. ⤇ false.]
     ^ cube abstraction not allowed for zero-dimensional match
  
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def bool : Type ≔ data [ true. | false. ] def bool.and (x y : bool) : bool ≔ match x, y [ true., true. ⤇ true. | true., false. ⤇ false. | false., true. ⤇ false. | false., false. ⤇ false.]
     ^ cube abstraction not allowed for zero-dimensional match
  
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def bool : Type ≔ data [ true. | false. ] def bool.and (x y : bool) : bool ≔ match x, y [ true., true. ⤇ true. | true., false. ⤇ false. | false., true. ⤇ false. | false., false. ⤇ false.]
     ^ cube abstraction not allowed for zero-dimensional match
  
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def bool : Type ≔ data [ true. | false. ] def bool.and (x y : bool) : bool ≔ match x, y [ true., true. ⤇ true. | true., false. ⤇ false. | false., true. ⤇ false. | false., false. ⤇ false.]
     ^ cube abstraction not allowed for zero-dimensional match
  
  [1]

  $ narya -v -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bar (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : Type ≔ match y2 [ zero. ↦ ℕ | suc. n ↦ bar n.0 n.1 n.2 ]'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ error[E0510]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bar (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : Type ≔ match y2 [ zero. ↦ ℕ | suc. n ↦ bar n.0 n.1 n.2 ]
     ^ e-dimensional match requires cube abstraction
  
  [1]

  $ narya -v -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bar (x : ℕ) (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : Type ≔ match x, y2 [ zero., zero. ↦ ℕ | zero., suc. n ↦ bar x n.0 n.1 n.2 | suc. _, zero. ↦ ℕ | suc. _, suc. n ↦ bar x n.0 n.1 n.2 ]'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ error[E0510]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bar (x : ℕ) (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : Type ≔ match x, y2 [ zero., zero. ↦ ℕ | zero., suc. n ↦ bar x n.0 n.1 n.2 | suc. _, zero. ↦ ℕ | suc. _, suc. n ↦ bar x n.0 n.1 n.2 ]
     ^ e-dimensional match requires cube abstraction
  
   ￫ error[E0510]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bar (x : ℕ) (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : Type ≔ match x, y2 [ zero., zero. ↦ ℕ | zero., suc. n ↦ bar x n.0 n.1 n.2 | suc. _, zero. ↦ ℕ | suc. _, suc. n ↦ bar x n.0 n.1 n.2 ]
     ^ e-dimensional match requires cube abstraction
  
  [1]

In a multiple match, all the branches that begin with the same constructor of a higher-dimensional discriminee can use a cube abstraction, and must do so if they bind a cube variable.

  $ cat >arrows.ny <<EOF
  > def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]
  > def B : Type ≔ data [ t. | f. ]
  > def g (x y : ℕ) (p : Id ℕ x y) (b : B) : B ≔ match p, b [
  > | zero., t. ⤇ t.
  > | zero., f. ⤇ f.
  > | suc. q, t. ⤇ t.
  > | suc. q, f. ⤇ f. ]
  > EOF

  $ narya arrows.ny

  $ cat >arrows2.ny <<EOF
  > def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]
  > def B : Type ≔ data [ t. | f. ]
  > def g (x y : ℕ) (p : Id ℕ x y) (b : B) : B ≔ match p, b [
  > | zero., _ ↦ t.
  > | suc. q, t. ⤇ t.
  > | suc. q, f. ↦ f. ]
  > def h (x y : ℕ) (p : Id ℕ x y) (b : B) : B ≔ match p, b [
  > | zero., _ ↦ t.
  > | suc. {_} {_} q, t. ↦ t.
  > | suc. {_} {_} q, f. ⤇ f. ]
  > EOF

  $ narya arrows2.ny
   ￫ error[E0510]
   ￭ $TESTCASE_ROOT/arrows2.ny
   6 | | suc. q, f. ↦ f. ]
     ^ e-dimensional match requires cube abstraction
  
  [1]

The pattern variables of a higher-dimensional match can be given explicit boundaries, in braces, like the variables of a non-cube higher-dimensional abstraction.

  $ narya -v pattern-boundary.ny
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant P defined
  
   ￫ info[I0000]
   ￮ constant bar defined
  
   ￫ info[I0000]
   ￮ constant bar′ defined
  
  bar′
    : (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  
  y0 y1 y2 ↦ match y2 [ suc. {m0} {m1} m2 ↦ m0 | zero. ↦ 0 ]
    : (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
  let only y0 : ℕ ≔ a0
  and y1 : ℕ ≔ a1
  and y2 : ℕ⁽ᵉ⁾ y0 y1 ≔ a2 in
  (match y2 [ suc. n ⤇ n.0 | zero. ⤇ 0 ] : ℕ)
    : ℕ
  
  let only y0 : ℕ ≔ a0
  and y1 : ℕ ≔ a1
  and y2 : ℕ⁽ᵉ⁾ y0 y1 ≔ a2 in
  (match y2 [ suc. {m0} {m1} m2 ↦ m0 | zero. ↦ 0 ] : ℕ)
    : ℕ
  
  y0 y1 y2 ⤇
  let⁽ᵉ⁾ only y0 : ℕ ≔ y0.2
  and y1 : ℕ ≔ y1.2
  and y2 : ℕ⁽ᵉ⁾ y0 y1 ≔ y2.2 in
  (match y2 [ suc. {m0} {m1} m2 ↦ m0 | zero. ↦ 0 ] : ℕ)
    : {y0₀ : ℕ} {y0₁ : ℕ} (y0₂ : ℕ⁽ᵉ⁾ y0₀ y0₁) {y1₀ : ℕ} {y1₁ : ℕ}
      (y1₂ : ℕ⁽ᵉ⁾ y1₀ y1₁) {y2₀ : ℕ⁽ᵉ⁾ y0₀ y1₀} {y2₁ : ℕ⁽ᵉ⁾ y0₁ y1₁}
      (y2₂ : ℕ⁽ᵉᵉ⁾ y0₂ y1₂ y2₀ y2₁)
      →⁽ᵉ⁾ ℕ⁽ᵉ⁾ (bar′ y0₀ y1₀ y2₀) (bar′ y0₁ y1₁ y2₁)
  
   ￫ info[I0000]
   ￮ constant baz defined
  
  y0 y1 y2 ↦
  match y2 [
  | suc. {m0} {𝑥} m2 ↦ match m0 [ suc. k ↦ k | zero. ↦ 1 ]
  | zero. ↦ 0]
    : (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ info[I0000]
   ￮ constant pred₀ defined
  
  y0 y1 y2 ↦
  match y2 [
  | suc. {𝑥} {𝑦} 𝑧 ↦ match 𝑥 [ suc. k ↦ k | zero. ↦ 1 ]
  | zero. ↦ 0]
    : (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ info[I0000]
   ￮ constant both defined
  
  y0 y1 y2 ↦
  match y2 [
  | suc. {𝑥} {𝑦} 𝑧 ↦ match 𝑥 [
    | suc. 𝑤 ↦ match 𝑦 [ suc. k1 ↦ k1 | zero. ↦ 3 ]
    | zero. ↦ match 𝑦 [ suc. 𝑤 ↦ 2 | zero. ↦ 1 ]]
  | zero. ↦ 0]
    : (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ hint[E1101]
   ￭ $TESTCASE_ROOT/pattern-boundary.ny
   64 | def bdry_top (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [
   65 | | zero. ↦ 0
   66 | | suc. {zero.} {m1} m2 ↦ m1
   67 | | suc. {suc. k} {m1} (zero.) ↦ k
   68 | | suc. {suc. k} {m1} (suc. {j0} {j1} j2) ↦ j1]
      ^ match will not refine the goal or context (index is not a free variable):
          suc. k
  
   ￫ info[I0000]
   ￮ constant bdry_top defined
  
  y0 y1 y2 ↦
  match y2 [
  | suc. {𝑥} {m1} m2 ↦ match 𝑥 [
    | suc. k ↦ match m2 [ suc. {j0} {j1} j2 ↦ j1 | zero. ↦ k ]
    | zero. ↦ m1]
  | zero. ↦ 0]
    : (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ info[I0000]
   ￮ constant pair_bdry defined
  
  y0 y1 y2 ↦
  match y2 [
  | pair. {𝑥} {𝑦} 𝑧 {𝑤} {b1} b2 ↦ match 𝑥 [ suc. k ↦ k | zero. ↦ b1 ]]
    : (y0 : P) (y1 : P) (y2 : P⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ info[I0000]
   ￮ constant hi defined
  
  y0 y1 y2 ↦
  match refl y2 [
  | suc. {𝑥} {m01} {m02} {m10} {m11} {m12} {m20} {m21} m22 ↦ match 𝑥 [
    | suc. k ↦ k
    | zero. ↦ 1]
  | zero. ↦ 0]
    : (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ info[I0000]
   ￮ constant qux defined
  
  y0 y1 y2 ↦ match y2 [ pair. {a0} {a1} a2 b ⤇ b.0 ]
    : (y0 : P) (y1 : P) (y2 : P⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ info[I0000]
   ￮ constant quux defined
  
  y0 y1 y2 ↦
  match refl y2 [
  | suc. {m00} {m01} {m02} {m10} {m11} {m12} {m20} {m21} m22 ↦ m00
  | zero. ↦ 0]
    : (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ info[I0000]
   ￮ constant deep defined
  
  y0 y1 y2 ↦
  match y2 [
  | suc. {m0} {m1} 𝑥 ↦ match 𝑥 [ suc. {k0} {k1} k2 ↦ k1 | zero. ↦ m0 ]
  | zero. ↦ 0]
    : (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  
   ￫ info[I0000]
   ￮ constant multi defined
  
  x y0 y1 y2 ↦
  match x [
  | suc. 𝑥 ↦ match y2 [ suc. {n0} {n1} n2 ↦ n1 | zero. ↦ 1 ]
  | zero. ↦ match y2 [ suc. {m0} {m1} m2 ↦ m0 | zero. ↦ 0 ]]
    : (x : ℕ) (y0 : ℕ) (y1 : ℕ) (y2 : ℕ⁽ᵉ⁾ y0 y1) → ℕ
  

They must be exactly one for each face of the pattern variable's cube.

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc.
  >   {m0}
  >   m2 ↦ m0 ]'
   ￫ error[E1111]
   ￭ command-line exec string
   3 |   m2 ↦ m0 ]
     ^ not enough boundary arguments for higher-dimensional pattern variable (need 1 more)
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc.
  >   {m0}
  >   {m1}
  >   {m2}
  >   m3 ↦ m0 ]'
   ￫ error[E1111]
   ￭ command-line exec string
   4 |   {m2}
     ^ too many boundary arguments for higher-dimensional pattern variable (1 extra)
  
  [1]

In particular, a zero-dimensional match has no boundary variables to name.

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (n : ℕ) : ℕ ≔ match n [ zero. ↦ 0 | suc.
  >   {m0}
  >   m ↦ m0 ]'
   ￫ error[E1111]
   ￭ command-line exec string
   2 |   {m0}
     ^ too many boundary arguments for higher-dimensional pattern variable (1 extra)
  
  [1]

Boundary patterns must be followed by the pattern they belong to.

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {m0} {m1} ↦ 0 ]'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {m0} {m1} ↦ 0 ]
     ^ parse error: boundary pattern must be followed by the pattern it belongs to
  
  [1]

An argument of a constructor that is modally filtered down to dimension zero has only one face, so in a higher-dimensional match with ↦ it is named by a single variable, which is not a cube variable.

  $ narya -e 'option parametric p (rel, Br) ≔ 2 and modal ≔ coreflector (discrete ≔ p) def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]' -e 'def D : Type ≔ data [ c. (x :♭| ℕ) (y : ℕ) ]' -e 'def h (d0 d1 : D) (d2 : Br D d0 d1) : ℕ ≔ match d2 [ c. x {y0} {y1} y2 ↦ x ]' -e 'about h'
  d0 d1 d2 ↦ match d2 [ c. x {y0} {y1} y2 ↦ x ]
    : (d0 : D) (d1 : D) (d2 : D⁽ᵖ⁾ d0 d1) → ℕ
  

Boundary patterns are patterns, so they have the same restrictions on variable names as other patterns.

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {m} {m} _ ↦ 0 ]'
   ￫ error[E1112]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {m} {m} _ ↦ 0 ]
     ^ variable name 'm' used more than once in match patterns
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {x.y} {_} _ ↦ 0 ]'
   ￫ error[E0202]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {x.y} {_} _ ↦ 0 ]
     ^ invalid local variable name: x.y
  
  [1]

A branch that leaves any of its pattern variables as a cube still requires the cube abstraction.

  $ narya -e 'def P : Type ≔ data [ pair. (x : P) (y : P) ] def bad (y0 y1 : P) (y2 : Id P y0 y1) : P ≔ match y2 [ pair. {a0} {a1} a2 b ↦ a0 ]'
   ￫ error[E0510]
   ￭ command-line exec string
   1 | def P : Type ≔ data [ pair. (x : P) (y : P) ] def bad (y0 y1 : P) (y2 : Id P y0 y1) : P ≔ match y2 [ pair. {a0} {a1} a2 b ↦ a0 ]
     ^ e-dimensional match requires cube abstraction
  
  [1]

And all the branches for a single constructor must name the same number of variables, since they all extend the context in the same way.

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {m0} {m1} (zero.) ↦ m0 | suc. n ⤇ n.0 ]'
   ￫ error[E1114]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {m0} {m1} (zero.) ↦ m0 | suc. n ⤇ n.0 ]
     ^ inconsistent patterns in match
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {zero.} {_} _ ↦ 1 | suc. {suc. k} _ ↦ k ]'
   ￫ error[E1114]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def bad (y0 y1 : ℕ) (y2 : Id ℕ y0 y1) : ℕ ≔ match y2 [ zero. ↦ 0 | suc. {zero.} {_} _ ↦ 1 | suc. {suc. k} _ ↦ k ]
     ^ inconsistent patterns in match
  
  [1]

  $ narya -v nondep.ny
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant Vec defined
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/nondep.ny
   4 | def idvec (A : Type) (n : ℕ) (v : Vec A n) : Vec A n ≔ match v return _ [ nil. ↦ nil. | cons. m x xs ↦ cons. m x xs ]
     ^ term synthesized type
         Vec A 0
       but is being checked against type
         Vec A n
       unequal terms:
         0
       does not equal
         n
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/nondep.ny
   4 | def idvec (A : Type) (n : ℕ) (v : Vec A n) : Vec A n ≔ match v return _ [ nil. ↦ nil. | cons. m x xs ↦ cons. m x xs ]
     ^ term synthesized type
         Vec A (suc. m)
       but is being checked against type
         Vec A n
       unequal terms:
         suc. m
       does not equal
         n
  
  [1]

While checking one branch of a match, the constant being defined is stuck at constructors whose branches haven't been checked yet:

  $ narya unchecked.ny -v -e 'def D (b : B) : Type ≔ match b [ t. ↦ data [ c. (_ : D f. → D f.) ] | f. ↦ ⊥ ] def x : D t. ≔ c. (y ↦ y) def z (w : D f.) : ⊥ ≔ w'
   ￫ info[I0000]
   ￮ constant B defined
  
   ￫ info[I0000]
   ￮ constant ⊥ defined
  
   ￫ info[I0000]
   ￮ constant D defined
  
   ￫ info[I0000]
   ￮ constant x defined
  
   ￫ info[I0000]
   ￮ constant z defined
  
  $ narya unchecked.ny -e 'def D (b c : B) : Type ≔ match b [ t. ↦ match c [ t. ↦ data [ c. (_ : D t. f. → D f. t.) ] | f. ↦ ⊥ ] | f. ↦ ⊥ ]'
  $ narya unchecked.ny -e 'def D (b : B) (g : B → B) : Type ≔ match g b return _ ↦ Type [ t. ↦ data [ c. (_ : D t. (_ ↦ f.) → ⊥) ] | f. ↦ ⊥ ]'
  $ narya unchecked.ny -e 'def D : Type ≔ let rec T : B → Type ≔ b ↦ match b [ t. ↦ data [ c. (_ : T f. → T f.) ] | f. ↦ ⊥ ] in T t.'
  $ narya unchecked.ny -fake-interact 'def D (b : B) : Type ≔ match b [ t. ↦ ? | f. ↦ ⊥ ] solve 0 ≔ data [ c. (_ : D f. → D f.) ] def x : D t. ≔ c. (y ↦ y)'
   ￫ info[I0000]
   ￮ constant D defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     b ≔ t. : B
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I0005]
   ￮ hole solved
  
   ￫ info[I0000]
   ￮ constant x defined
  

In particular, it isn't yet equal to the value that the later branch will give it:

  $ narya unchecked.ny -e 'def D (b : B) : Type ≔ match b [ t. ↦ data [ c. (g : ⊥ → B) (x : D f.) (_ : (h : B → Type) → h (g x)) ] | f. ↦ ⊥ ]'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def D (b : B) : Type ≔ match b [ t. ↦ data [ c. (g : ⊥ → B) (x : D f.) (_ : (h : B → Type) → h (g x)) ] | f. ↦ ⊥ ]
     ^ term synthesized type
         D f.
       but is being checked against type
         ⊥
       unequal head constants:
         D
       does not equal
         ⊥
  
  [1]
