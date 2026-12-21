  $ narya -v constrs.ny
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant twos defined
  
   ￫ info[I0002]
   ￮ notation «_ + _» defined
  
   ￫ info[I0000]
   ￮ constant threes defined
  
   ￫ info[I0002]
   ￮ notation «_ * _ * _» defined
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0000]
   ￮ constant a2 defined
  
  a + a
    : twos
  
   ￫ info[I0000]
   ￮ constant a3 defined
  
  a * a * a
    : threes
  
  $ narya minus.ny
  2
    : ℤ
  
  negsuc. 1
    : ℤ
  
  2
    : ℤ
  
  negsuc. 1
    : ℤ
  
  negsuc. 1
    : ℤ
  
  2
    : ℤ
  
  negsuc. 1
    : ℤ
  
  2
    : ℤ
  
  4
    : ℤ
  
  negsuc. 3
    : ℤ
  
  0
    : ℤ
  
  0
    : ℤ
  

  $ narya -v subminusminus.ny
   ￫ warning[W2400]
   ￮ not re-executing echo/synth/show commands when loading compiled file $TESTCASE_ROOT/minus.nyo
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/minus.ny (compiled)
  
   ￫ info[I0002]
   ￮ notation «_ - _» defined
  
   ￫ info[I0002]
   ￮ notation «- _» defined
  
  2
    : ℤ
  
  negsuc. 1
    : ℤ
  
  2
    : ℤ
  
  negsuc. 1
    : ℤ
  
  negsuc. 1
    : ℤ
  
  2
    : ℤ
  
  0
    : ℤ
  
  0
    : ℤ
  
   ￫ warning[E2100]
   ￭ $TESTCASE_ROOT/subminusminus.ny
    5 | notation(0) "-" x ≔ ℤ.minus x
      ^ previous definition
   16 | notation(0) "-" x ≔ ℤ.minus x
      ^ redefining constant: notations.«- _»
  
   ￫ warning[E2209]
   ￮ replacing printing notation for ℤ.minus (previous notation will still be parseable)
  
   ￫ info[I0002]
   ￮ notation «- _» defined
  
  2
    : ℤ
  
   ￫ error[E0201]
   ￭ $TESTCASE_ROOT/subminusminus.ny
   19 | echo - two
      ^ potential ambiguity (one notation is a prefix of another). Notations involved:
          «- _»
          «- _»
  
  [1]

  $ narya -v minussubminus.ny
   ￫ warning[W2400]
   ￮ not re-executing echo/synth/show commands when loading compiled file $TESTCASE_ROOT/minus.nyo
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/minus.ny (compiled)
  
   ￫ info[I0002]
   ￮ notation «- _» defined
  
   ￫ info[I0002]
   ￮ notation «_ - _» defined
  
  2
    : ℤ
  
  negsuc. 1
    : ℤ
  
  2
    : ℤ
  
  negsuc. 1
    : ℤ
  
  negsuc. 1
    : ℤ
  
  2
    : ℤ
  
  0
    : ℤ
  
  0
    : ℤ
  
   ￫ warning[E2100]
   ￭ $TESTCASE_ROOT/minussubminus.ny
    3 | notation(0) "-" x ≔ ℤ.minus x
      ^ previous definition
   16 | notation(0) "-" x ≔ ℤ.minus x
      ^ redefining constant: notations.«- _»
  
   ￫ warning[E2209]
   ￮ replacing printing notation for ℤ.minus (previous notation will still be parseable)
  
   ￫ info[I0002]
   ￮ notation «- _» defined
  
  2
    : ℤ
  
   ￫ error[E0201]
   ￭ $TESTCASE_ROOT/minussubminus.ny
   19 | echo - two
      ^ potential ambiguity (one notation is a prefix of another). Notations involved:
          «- _»
          «- _»
  
  [1]

  $ narya -v minusminussub.ny
   ￫ warning[W2400]
   ￮ not re-executing echo/synth/show commands when loading compiled file $TESTCASE_ROOT/minus.nyo
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/minus.ny (compiled)
  
   ￫ info[I0002]
   ￮ notation «- _» defined
  
   ￫ warning[E2100]
   ￭ $TESTCASE_ROOT/minusminussub.ny
   3 | notation(0) "-" x ≔ ℤ.minus x
     ^ previous definition
   4 | notation(0) "-" x ≔ ℤ.minus x
     ^ redefining constant: notations.«- _»
  
   ￫ warning[E2209]
   ￮ replacing printing notation for ℤ.minus (previous notation will still be parseable)
  
   ￫ info[I0002]
   ￮ notation «- _» defined
  
   ￫ info[I0002]
   ￮ notation «_ - _» defined
  
  2
    : ℤ
  
  negsuc. 1
    : ℤ
  
  2
    : ℤ
  
  negsuc. 1
    : ℤ
  
   ￫ error[E0201]
   ￭ $TESTCASE_ROOT/minusminussub.ny
   12 | echo - two
      ^ potential ambiguity (one notation is a prefix of another). Notations involved:
          «- _»
          «- _»
  
  [1]

  $ narya negtight.ny
  b * c
    : A
  
  c
    : A
  
  a
    : A
  
  b
    : A
  
  a * b
    : A
  
  a
    : A
  

  $ narya argparens.ny
  f (- a)
    : A
  
  g (- a) b
    : A
  
  g a (- b)
    : A
  
  f a - b
    : A
  
  - a
    : A
  
  f (- - a)
    : A
  
  f (| a |)
    : A
  
  f (| - a |)
    : A
  
  f a | b
    : A
  

  $ narya bracketpostfix.ny
  a [
    : A
  
  a
    : A
  

  $ narya implicitargs.ny
  F a , e
    : Id A a a
  
   ￫ warning[E2209]
   ￮ replacing printing notation for f (previous notation will still be parseable)
  
  (K a) e
    : Id A a a
  
  g a {y ↦ y} {y ↦ y} (y ⤇ y.2)
    : Id A a a
  
   ￫ warning[E2209]
   ￮ replacing printing notation for g (previous notation will still be parseable)
  
  (L a) {y ↦ y} {y ↦ y} (y ⤇ y.2)
    : Id A a a
  

  $ narya -show-implicits implicitargs.ny
  f a {a} {a} e
    : Id A a a
  
   ￫ warning[E2209]
   ￮ replacing printing notation for f (previous notation will still be parseable)
  
  (K a) {a} {a} e
    : Id A a a
  
  g a {y ↦ y} {y ↦ y} (y ⤇ y.2)
    : Id A a a
  
   ￫ warning[E2209]
   ￮ replacing printing notation for g (previous notation will still be parseable)
  
  (L a) {y ↦ y} {y ↦ y} (y ⤇ y.2)
    : Id A a a
  
