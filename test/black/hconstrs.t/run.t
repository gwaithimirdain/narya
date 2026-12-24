Higher constructors of datatypes

  $ narya interval.ny
  seg.1.
    : I⁽ᵖᵖ⁾ {0} {0} (rel 0) {1} {1} (rel 1) seg. seg.
  
  seg.2.
    : I⁽ᵖᵖ⁾ {0} {1} seg. {0} {1} seg. (rel 0) (rel 1)
  
  seg.1.
    : I⁽ᵖᵖ⁾ {0} {0} (rel 0) {1} {1} (rel 1) seg. seg.
  
  seg.
    : I⁽ᵖ⁾ 0 1
  
  seg.1.
    : I⁽ᵖᵖ⁾ {0} {0} (rel 0) {1} {1} (rel 1) seg. seg.
  
  seg.2.
    : I⁽ᵖᵖ⁾ {0} {1} seg. {0} {1} seg. (rel 0) (rel 1)
  
  seg.
    : I⁽ᵖ⁾ 0 1
  
  seg.1.
    : I⁽ᵖᵖ⁾ {0} {0} (rel 0) {1} {1} (rel 1) seg. seg.
  
  seg.2.
    : I⁽ᵖᵖ⁾ {0} {1} seg. {0} {1} seg. (rel 0) (rel 1)
  
  seg.2.
    : I⁽ᵖᵖᵖ⁾ {0} {0} {rel 0} {1} {1} {rel 1} {seg.} {seg.} seg.1. {0} {0}
        {rel 0} {1} {1} {rel 1} {seg.} {seg.} seg.1. {rel 0} {rel 0} 0⁽ᵖᵖ⁾
        {rel 1} {rel 1} 1⁽ᵖᵖ⁾ seg.2. seg.2.
  
  seg.3.
    : I⁽ᵖᵖᵖ⁾ {0} {1} {seg.} {0} {1} {seg.} {rel 0} {rel 1} seg.2. {0} {1}
        {seg.} {0} {1} {seg.} {rel 0} {rel 1} seg.2. {rel 0} {rel 1} seg.2.
        {rel 0} {rel 1} seg.2. 0⁽ᵖᵖ⁾ 1⁽ᵖᵖ⁾
  
  seg.1.
    : I⁽ᵖᵖᵖ⁾ {0} {0} {rel 0} {0} {0} {rel 0} {rel 0} {rel 0} 0⁽ᵖᵖ⁾ {1} {1}
        {rel 1} {1} {1} {rel 1} {rel 1} {rel 1} 1⁽ᵖᵖ⁾ {seg.} {seg.} seg.1.
        {seg.} {seg.} seg.1. seg.1. seg.1.
  
  Gel I Bool R
    : Type⁽ᵖ⁾ I Bool
  
  1
    : I
  
  seg.
    : I⁽ᵖ⁾ 0 1
  
  1
    : I
  
  S
    : I⁽ᵖ⁾ 0 1
  

Parameters, indices, and recursion

  $ narya params.ny
  A ↦
  data [
  | in. (a : A)
  | seg.p. (a0 : A.0) (a1 : A.1) (a2 : A.2 a0 a1)
    : W⁽ᵖ⁾ A.2 (in. a0) (in. a1) ]
    : (A : Type) → Type
  
  A B f w ↦
  match w [
  | in. a ↦ in. (f a)
  | seg.p. a0 a1 a2 ↦ seg. (f.0 a0) (f.1 a1) (f.2 a2)]
    : (A : Type) (B : Type) (f : A → B) (w : W A) → W B
  
  A2 a0 a1
    : Type
  
  data [
  | in. (A : Type) (a : A) : V A
  | seg.p. (A : Type) (a : A) : V⁽ᵖ⁾ (Br A) (in. A a) (in. A a) ]
    : Type → Type
  
  rel a0
    : Br A0 a0 a0
  
  prop (k0 a0) (k0 b0)
    : Br B (k0 a0) (k0 b0)
  

A two-dimensional constructor

  $ narya square.ny
  data [
  | pt.
  | a.p. : T⁽ᵖ⁾ pt. pt.
  | b.p. : T⁽ᵖ⁾ pt. pt.
  | s.pp. : T⁽ᵖᵖ⁾ {pt.} {pt.} a. {pt.} {pt.} a. b. b. ]
    : Type
  
  s.21.
    : T⁽ᵖᵖ⁾ {pt.} {pt.} b. {pt.} {pt.} b. a. a.
  
  s.21.
    : T⁽ᵖᵖ⁾ {pt.} {pt.} b. {pt.} {pt.} b. a. a.
  
  s.12.
    : T⁽ᵖᵖ⁾ {pt.} {pt.} a. {pt.} {pt.} a. b. b.
  
  s.31.
    : T⁽ᵖᵖᵖ⁾ {pt.} {pt.} {b.} {pt.} {pt.} {b.} {pt.} {pt.} b.2. {pt.} {pt.}
        {b.} {pt.} {pt.} {b.} {pt.} {pt.} b.2. {a.} {a.} s.21. {a.} {a.}
        s.21. a.1. a.1.
  

Nullary parametricity

  $ narya nullary.ny
  A ↦
  data [
  | zero. (𝑥 : A)
  | seg.p. (a : A.0 .) : J⁽ᵖ⁾ A.0 .
  | pt.p. : J⁽ᵖ⁾ A.0 . ]
    : (A : Type) → Type
  
  seg. b
    : J⁽ᵖ⁾ (Br B) .
  
  zero. (rel b0)
    : J⁽ᵖ⁾ (Br B) .
  
  seg.1. (rel b)
    : J⁽ᵖᵖ⁾ B⁽ᵖᵖ⁾ . .
  
  seg.2. (rel b)
    : J⁽ᵖᵖ⁾ B⁽ᵖᵖ⁾ . .
  

Reformatting is idempotent and preserves comments

  $ cat >reformat.ny <<'EOS'
  > option parametric p (rel, Br) ≔ 2
  > def I : Type ≔ data [ zero. | one. ` c1
  >  | seg.p. {` c2 `} : Br I zero. one. ]
  > def f (x:I) : I ≔ match x [ zero. ` c0
  >  ↦ zero. | one. ↦ one. | seg.p. {` block `} ↦ ` line
  >    seg.  {` after `} ]
  > def s : I⁽ᵖᵖ⁾ {zero.} {one.} seg. {zero.} {one.} seg. (rel (zero. : I)) (rel (one. : I)) ≔ seg..2. ` end
  > EOS
  $ narya reformat.ny
  $ cat reformat.ny
  option parametric p (rel, Br) ≔ 2
  
  def I : Type ≔ data [
  | zero.
  | one. ` c1
  | seg.p. {` c2 `} : Br I zero. one. ]
  
  def f (x : I) : I ≔ match x [
  | zero. ` c0
    ↦
    zero.
  | one. ↦ one.
  | seg.p. {` block `} ↦ ` line
    seg. {` after `} ]
  
  def s
    : I⁽ᵖᵖ⁾ {zero.} {one.} seg. {zero.} {one.} seg. (rel (zero. : I))
        (rel (one. : I))
    ≔ seg.2. ` end
  $ cp reformat.ny again.ny
  $ narya again.ny
  $ diff reformat.ny again.ny

Compiled files

  $ narya -v -e 'option parametric p (rel, Br) ≔ 2 import "reformat" echo rel f (seg. : Br I zero. one.)'
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/reformat.ny (compiled)
  
  seg.
    : I⁽ᵖ⁾ 0 1
  

Splitting

  $ narya -fake-interact 'option parametric p (rel, Br) ≔ 2 import "reformat" def W (A : Type) : Type ≔ data [ in. (a : A) | sg.p. (a0 : A.0) (a1 : A.1) (a2 : A.2 a0 a1) : W⁽ᵖ⁾ A.2 (in. a0) (in. a1) ] def s (x y : I) (z : Br I x y) (u v : W I) (w : W⁽ᵖ⁾ (rel I) u v) : I ≔ ? split 0 ≔ x, u split 0 ≔ w' | grep -A20 split
   ￮ split successful, hole could be solved by:
       match x, u [
       | zero., in. a ↦ ?
       | zero., sg.p. a0 a1 a2 ↦ ?
       | one., in. a ↦ ?
       | one., sg.p. a0 a1 a2 ↦ ?
       | seg.p., in. a ↦ ?
       | seg.p., sg.p. a0 a1 a2 ↦ ?]
  
   ￫ info[I0009]
   ￮ split successful, hole could be solved by:
       match w [ in. a ⤇ ? | sg.p. a0 a1 a2 ⤇ ? | sg.1. a0 a1 a2 ⤇ ? ]
  

  $ narya -fake-interact 'option parametric p (rel, Br) ≔ 2 def V : Type ≔ data [ c.p. (x : V) : Br V x x ] axiom v : V def s4 : Br V v v ≔ ? split 0 ≔ _ def s5 : V ≔ ? split 1 ≔ _ def s6 : V⁽ᵖᵖ⁾ {v} {v} (rel v) {v} {v} (rel v) (rel v) (rel v) ≔ ? split 2 ≔ _' | grep -A2 split
   ￮ split successful, hole could be solved by:
       c.1. ?
  
  --
   ￮ invalid split: goal belongs to a datatype with only a higher-dimensional constructor
  
   ￫ info[I0000]
  --
   ￮ invalid split: goal belongs to a datatype whose constructor can be applied in multiple ways
  

Errors in declarations

  $ narya errors.ny -e 'def A : Type ≔ data [ c.p. ]'
   ￫ error[E1511]
   ￭ command-line exec string
   1 | def A : Type ≔ data [ c.p. ]
     ^ missing type for higher constructor c.p.
  
  [1]
  $ narya errors.ny -e 'def A : Type ≔ data [ c.p. : Type ]'
   ￫ error[E1505]
   ￭ command-line exec string
   1 | def A : Type ≔ data [ c.p. : Type ]
     ^ invalid output type for constructor c:
       head must be a fully instantiated higher-dimensional version of current datatype
  
  [1]
  $ narya errors.ny -e 'def A : Type ≔ data [ c. | d.p. : A ]'
   ￫ error[E1505]
   ￭ command-line exec string
   1 | def A : Type ≔ data [ c. | d.p. : A ]
     ^ invalid output type for constructor d:
       head must be a fully instantiated higher-dimensional version of current datatype
  
  [1]
  $ narya errors.ny -e 'def A : Type ≔ data [ c. | d.p. : A⁽ᵖᵖ⁾ {c.} {c.} (rel (c. : A)) {c.} {c.} (rel (c. : A)) (rel (c. : A)) (rel (c. : A)) ]'
   ￫ error[E1505]
   ￭ command-line exec string
   1 | def A : Type ≔ data [ c. | d.p. : A⁽ᵖᵖ⁾ {c.} {c.} (rel (c. : A)) {c.} {c.} (rel (c. : A)) (rel (c. : A)) (rel (c. : A)) ]
     ^ invalid output type for constructor d:
       must be a version of the datatype of the constructor's dimension
  
  [1]
  $ narya errors.ny -e 'def A : Type ≔ data [ c. | c.p. : Br A c. c. ]'
   ￫ error[E1503]
   ￭ command-line exec string
   1 | def A : Type ≔ data [ c. | c.p. : Br A c. c. ]
     ^ duplicate constructor in datatype: c
  
  [1]
  $ narya errors.ny -e 'def A (X : Type) : Type ≔ data [ c. | d.p. : A⁽ᵖ⁾ (rel X.0) c. c. ]'
   ￫ error[E1505]
   ￭ command-line exec string
   1 | def A (X : Type) : Type ≔ data [ c. | d.p. : A⁽ᵖ⁾ (rel X.0) c. c. ]
     ^ invalid output type for constructor d: unequal head variables: X.1
       does not equal X.0
  
  [1]
  $ narya errors.ny -e 'def A : Type ≔ data [ c. | d.x. : Br A c. c. ]'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | def A : Type ≔ data [ c. | d.x. : Br A c. c. ]
     ^ parse error: invalid dimension of higher constructor
  
  [1]

Errors in applications

  $ narya errors.ny -e 'def x : I ≔ seg.'
   ￫ error[E1005]
   ￭ command-line exec string
   1 | def x : I ≔ seg.
     ^ constructor seg of datatype
         I
       has intrinsic dimension p and used at dimension 0, can't have empty suffix
  
  [1]
  $ narya errors.ny -e 'def x : Br I zero. one. ≔ seg.2.'
   ￫ error[E1005]
   ￭ command-line exec string
   1 | def x : Br I zero. one. ≔ seg.2.
     ^ constructor seg of datatype
         I
       has intrinsic dimension p and used at dimension p, can't have suffix .2
  
  [1]
  $ narya errors.ny -e 'def x : Br I zero. one. ≔ seg.p.'
   ￫ error[E1005]
   ￭ command-line exec string
   1 | def x : Br I zero. one. ≔ seg.p.
     ^ constructor seg of datatype
         I
       has intrinsic dimension p and used at dimension p, can't have suffix .p
  
  [1]
  $ narya errors.ny -e 'def x : Br I one. zero. ≔ seg.'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def x : Br I one. zero. ≔ seg.
     ^ term synthesized type
         I⁽ᵖ⁾ 0 1
       but is being checked against type
         I⁽ᵖ⁾ 1 0
       unequal constructors:
         zero
       does not equal
         one
  
  [1]
  $ narya errors.ny -e 'def x : I ≔ zero.1.'
   ￫ error[E1005]
   ￭ command-line exec string
   1 | def x : I ≔ zero.1.
     ^ constructor zero of datatype
         I
       has intrinsic dimension 0 and used at dimension 0, can't have suffix .1
  
  [1]
  $ narya errors.ny -e 'def x : I⁽ᵖᵖ⁾ {zero.} {one.} seg. {zero.} {one.} seg. (rel (zero. : I)) (rel (one. : I)) ≔ seg.'
   ￫ error[E1005]
   ￭ command-line exec string
   1 | def x : I⁽ᵖᵖ⁾ {zero.} {one.} seg. {zero.} {one.} seg. (rel (zero. : I)) (rel (one. : I)) ≔ seg.
     ^ constructor seg of datatype
         I
       has intrinsic dimension p and used at dimension pp, can't have empty suffix
  
  [1]
  $ narya errors.ny -e 'def x : I⁽ᵖᵖ⁾ {zero.} {one.} seg. {zero.} {one.} seg. (rel (zero. : I)) (rel (one. : I)) ≔ seg.1.'
   ￫ error[E1002]
   ￭ command-line exec string
   1 | def x : I⁽ᵖᵖ⁾ {zero.} {one.} seg. {zero.} {one.} seg. (rel (zero. : I)) (rel (one. : I)) ≔ seg.1.
     ^ instantiation arguments of datatype must be matching constructors:
       expected
         seg.1.
       but got
         zero
  
  [1]

Errors in matches

  $ narya errors.ny -e 'def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. ]'
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. ]
     ^ missing match clause for constructor seg.p.
  
  [1]
  $ narya errors.ny -e 'def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. | seg. ↦ seg. ]'
   ￫ error[E1108]
   ￭ command-line exec string
   1 | def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. | seg. ↦ seg. ]
     ^ datatype I being matched against has no constructor seg
  
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. | seg. ↦ seg. ]
     ^ missing match clause for constructor seg.p.
  
  [1]
  $ narya errors.ny -e 'def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. | seg.p. ↦ seg. ]'
   ￫ error[E1109]
   ￭ command-line exec string
   1 | def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. | seg.p. ↦ seg. ]
     ^ constructor seg.p. appears twice in match
  
  [1]
  $ narya errors.ny -e 'def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ zero. | seg.p. ↦ seg. ]'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def f (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ zero. | seg.p. ↦ seg. ]
     ^ term synthesized type
         I⁽ᵖ⁾ 0 1
       but is being checked against type
         I⁽ᵖ⁾ 0 0
       unequal constructors:
         one
       does not equal
         zero
  
  [1]
  $ narya errors.ny -e 'def f (x y : I) (z : Br I x y) : I ≔ match z [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ]'
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def f (x y : I) (z : Br I x y) : I ≔ match z [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ]
     ^ missing match clause for constructor seg.1.
  
  [1]
  $ narya errors.ny -e 'def f (x : I) : I ≔ x' -e 'def g (x : I) : I ≔ match f x [ zero. ↦ zero. | one. ↦ zero. | seg.p. ↦ seg. ]'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def g (x : I) : I ≔ match f x [ zero. ↦ zero. | one. ↦ zero. | seg.p. ↦ seg. ]
     ^ term synthesized type
         I⁽ᵖ⁾ 0 1
       but is being checked against type
         I⁽ᵖ⁾ 0 0
       unequal constructors:
         one
       does not equal
         zero
  
  [1]
  $ narya errors.ny -e 'def V : Type ≔ data [ c.p. (x : V) : Br V x x ] def f : V → I ≔ [ ]'
   ￫ error[E1107]
   ￭ command-line exec string
   1 | def V : Type ≔ data [ c.p. (x : V) : Br V x x ] def f : V → I ≔ [ ]
     ^ missing match clause for constructor c.p.
  
  [1]
  $ narya errors.ny -e 'def f (x : I) : I ≔ x' -e 'def g (x : I) : I ≔ let y ≔ match f x [ zero. ↦ (zero. : I) | one. ↦ one. | seg.p. ↦ seg. ] in y'
   ￫ error[E0400]
   ￭ command-line exec string
   1 | def g (x : I) : I ≔ let y ≔ match f x [ zero. ↦ (zero. : I) | one. ↦ one. | seg.p. ↦ seg. ] in y
     ^ non-synthesizing term in synthesizing position (match on a datatype with higher constructors, without a motive)
  
  [1]

A match that isn't a variable match can't be part of the case tree, which gives a hint, unless it was outside a case tree to begin with

  $ cat >hint.ny <<'EOS'
  > option parametric p (rel, Br) ≔ 2
  > 
  > def I : Type ≔ data [ zero. | one. | seg.p. : Br I zero. one. ]
  > 
  > def id (x : I) : I ≔ x
  > 
  > def nonvar (x : I) : I ≔ match id x [
  > | zero. ↦ zero.
  > | one. ↦ one.
  > | seg.p. ↦ seg.]
  > 
  > def nondep (x : I) : I ≔ match x return _ ↦ _ [
  > | zero. ↦ zero.
  > | one. ↦ one.
  > | seg.p. ↦ seg.]
  > 
  > def motive (x : I) : I ≔ match x return _ ↦ I [
  > | zero. ↦ zero.
  > | one. ↦ one.
  > | seg.p. ↦ seg.]
  > 
  > def boundary (x : I) (z : Br I x x) : I ≔ match z [
  > | zero. ⤇ zero.
  > | one. ⤇ one.
  > | seg.1. ⤇ one.
  > | seg.p. ⤇ seg.]
  > 
  > def kinetic (x : I) : I
  >   ≔ id (match id x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ])
  > 
  > def letbound (x : I) : I ≔
  >   let y : I ≔ match id x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ] in
  >   y
  > 
  > def var (x : I) : I ≔ match x [
  > | zero. ↦ zero.
  > | one. ↦ one.
  > | seg.p. ↦ seg.]
  > 
  > def Bool : Type ≔ data [ t. | f. ]
  > 
  > def idb (b : Bool) : Bool ≔ b
  > 
  > def ordinary (b : Bool) : Bool ≔ match idb b [ t. ↦ f. | f. ↦ t. ]
  > EOS
  $ narya -v hint.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0000]
   ￮ constant I defined
  
   ￫ info[I0000]
   ￮ constant id defined
  
   ￫ hint[E1120]
   ￭ $TESTCASE_ROOT/hint.ny
    7 | def nonvar (x : I) : I ≔ match id x [
    8 | | zero. ↦ zero.
    9 | | one. ↦ one.
   10 | | seg.p. ↦ seg.]
      ^ datatype I has higher constructors, so a match against it that isn't a variable match can't be part of a case tree; wrapping it in an auxiliary function
  
   ￫ info[I0000]
   ￮ constant nonvar defined
  
   ￫ hint[E1120]
   ￭ $TESTCASE_ROOT/hint.ny
   12 | def nondep (x : I) : I ≔ match x return _ ↦ _ [
   13 | | zero. ↦ zero.
   14 | | one. ↦ one.
   15 | | seg.p. ↦ seg.]
      ^ datatype I has higher constructors, so a match against it that isn't a variable match can't be part of a case tree; wrapping it in an auxiliary function
  
   ￫ info[I0000]
   ￮ constant nondep defined
  
   ￫ hint[E1120]
   ￭ $TESTCASE_ROOT/hint.ny
   17 | def motive (x : I) : I ≔ match x return _ ↦ I [
   18 | | zero. ↦ zero.
   19 | | one. ↦ one.
   20 | | seg.p. ↦ seg.]
      ^ datatype I has higher constructors, so a match against it that isn't a variable match can't be part of a case tree; wrapping it in an auxiliary function
  
   ￫ info[I0000]
   ￮ constant motive defined
  
   ￫ hint[E1101]
   ￭ $TESTCASE_ROOT/hint.ny
   22 | def boundary (x : I) (z : Br I x x) : I ≔ match z [
   23 | | zero. ⤇ zero.
   24 | | one. ⤇ one.
   25 | | seg.1. ⤇ one.
   26 | | seg.p. ⤇ seg.]
      ^ match will not refine the goal or context (duplicate variable in indices):
          x
  
   ￫ hint[E1120]
   ￭ $TESTCASE_ROOT/hint.ny
   22 | def boundary (x : I) (z : Br I x x) : I ≔ match z [
   23 | | zero. ⤇ zero.
   24 | | one. ⤇ one.
   25 | | seg.1. ⤇ one.
   26 | | seg.p. ⤇ seg.]
      ^ datatype I has higher constructors, so a match against it that isn't a variable match can't be part of a case tree; wrapping it in an auxiliary function
  
   ￫ info[I0000]
   ￮ constant boundary defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/hint.ny
   29 |   ≔ id (match id x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ])
      ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant kinetic defined
  
   ￫ hint[E1120]
   ￭ $TESTCASE_ROOT/hint.ny
   32 |   let y : I ≔ match id x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ] in
      ^ datatype I has higher constructors, so a match against it that isn't a variable match can't be part of a case tree; wrapping it in an auxiliary function
  
   ￫ info[I0000]
   ￮ constant letbound defined
  
   ￫ info[I0000]
   ￮ constant var defined
  
   ￫ info[I0000]
   ￮ constant Bool defined
  
   ￫ info[I0000]
   ￮ constant idb defined
  
   ￫ info[I0000]
   ￮ constant ordinary defined
  

For now, higher constructors are kept apart from the HOTT direction

  $ narya -e 'def S : Type ≔ data [ base. | loop.e. : Id S base. base. ]'
   ￫ error[E1510]
   ￭ command-line exec string
   1 | def S : Type ≔ data [ base. | loop.e. : Id S base. base. ]
     ^ higher constructor loop.e. may not involve the HOTT direction e
  
  [1]
  $ cat >hott.ny <<'EOS'
  > option parametric p (rel, Br) ≔ 2
  > def S : Type ≔ data [ base. | loop.p. : Br S base. base. ]
  > def f (x : S) : S ≔ match x [ base. ↦ base. | loop.p. ↦ loop. ]
  > echo refl (loop. : Br S base. base.)
  > EOS
  $ narya hott.ny
  loop.1.
    : S⁽ᵖᵉ⁾ {base.} {base.} base. {base.} {base.} base. loop. loop.
  
  $ narya hott.ny -e 'def g (x y : S) (z : Id S x y) : S ≔ match z [ base. ⤇ base. | loop.p. ⤇ loop. ]'
  loop.1.
    : S⁽ᵖᵉ⁾ {base.} {base.} base. {base.} {base.} base. loop. loop.
  
   ￫ error[E1119]
   ￭ command-line exec string
   1 | def g (x y : S) (z : Id S x y) : S ≔ match z [ base. ⤇ base. | loop.p. ⤇ loop. ]
     ^ datatype S has higher constructors, so its e-dimensional version can't be matched against, since that involves the HOTT direction e
  
  [1]
  $ narya hott.ny -e 'def g (x y : S) (z : Id S x y) : S ≔ match f⁽ᵉ⁾ z [ base. ⤇ base. | loop.p. ⤇ loop. ]'
  loop.1.
    : S⁽ᵖᵉ⁾ {base.} {base.} base. {base.} {base.} base. loop. loop.
  
   ￫ error[E1119]
   ￭ command-line exec string
   1 | def g (x y : S) (z : Id S x y) : S ≔ match f⁽ᵉ⁾ z [ base. ⤇ base. | loop.p. ⤇ loop. ]
     ^ datatype S has higher constructors, so its e-dimensional version can't be matched against, since that involves the HOTT direction e
  
  [1]

Window modalities are not yet supported for higher datatypes, but matching with a trivial window is fine in a modal theory

  $ cat >modal.ny <<'EOS'
  > option parametric p (rel, Br) ≔ 2 and modal ≔ spatial
  > def I : Type ≔ data [ zero. | one. | seg.p. : Br I zero. one. ]
  > def f (A :♭| Type) (x : I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ]
  > def g (A :♭| Type) : Br I (f A zero.) (f A one.) ≔ rel f (rel A) (seg. : Br I zero. one.)
  > echo (A ↦ rel f (rel A) (seg. : Br I zero. one.) : (A :♭| Type) → Br I zero. one.)
  > EOS
  $ narya modal.ny
  A ↦ seg.
    : (A :♭| Type) → I⁽ᵖ⁾ 0 1
  
  $ narya modal.ny -e 'def h (x :♭| I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ]'
  A ↦ seg.
    : (A :♭| Type) → I⁽ᵖ⁾ 0 1
  
   ￫ error[E0100]
   ￭ command-line exec string
   1 | def h (x :♭| I) : I ≔ match x [ zero. ↦ zero. | one. ↦ one. | seg.p. ↦ seg. ]
     ^ unimplemented: modal matches on datatypes with higher constructors
  
  [1]
