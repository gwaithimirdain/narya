Recursive let-bindings

  $ cat >letrec.ny <<EOF
  > def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]
  > def times (x y : ℕ) : ℕ ≔
  >   let rec plus : ℕ → ℕ → ℕ ≔ m n ↦ match n [ zero. ↦ m | suc. p ↦ suc. (plus m p) ] in
  >   match y [ zero. ↦ zero. | suc. z ↦ plus (times x z) x ]
  > EOF

  $ narya -v letrec.ny -e 'echo times 3 4' -e 'echo times'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant times defined
  
  12
    : ℕ
  
  times
    : (x : ℕ) (y : ℕ) → ℕ
  
In kinetic terms

  $ cat >letrec-k.ny <<EOF
  > def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]
  > def idℕ : ℕ → ℕ ≔ x ↦ x
  > def times (x y : ℕ) : ℕ ≔ idℕ
  >   (let rec plus : ℕ → ℕ → ℕ ≔ m n ↦ match n [ zero. ↦ m | suc. p ↦ suc. (plus m p) ] in
  >    match y [ zero. ↦ zero. | suc. z ↦ plus (times x z) x ])
  > EOF

  $ narya -v letrec-k.ny -e 'echo times 3 4' -e 'echo times'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant idℕ defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/letrec-k.ny
   5 |    match y [ zero. ↦ zero. | suc. z ↦ plus (times x z) x ])
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant times defined
  
  12
    : ℕ
  
  times
    : (x : ℕ) (y : ℕ) → ℕ
  
Local recursive datatypes

  $ cat >letrec-ty.ny <<EOF
  > def adder : Type ≔ sig (t : Type, one : t, plus : t → t → t)
  > def ℕadder : adder ≔
  >   let rec ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] in
  >   let rec plus : ℕ → ℕ → ℕ ≔ x y ↦ match y [ zero. ↦ x | suc. y ↦ suc. (plus x y) ] in
  >   (ℕ, suc. zero., plus)
  > EOF

  $ narya -v letrec-ty.ny -e "echo ℕadder .plus (ℕadder .one) (ℕadder .one)"
   ￫ info[I0000]
   ￮ constant adder defined
  
   ￫ info[I0000]
   ￮ constant ℕadder defined
  
  2
    : ℕadder._ℕ
  

Local mutually recursive definitions

  $ cat >even-odd.ny <<EOF
  > def bool : Type ≔ data [ false. | true. ]
  > def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]
  > def even_odd : sig ( even : ℕ → bool, odd : ℕ → bool) ≔
  >   let rec even : ℕ → bool ≔ [ zero. ↦ true. | suc. n ↦ odd n ]
  >   and odd : ℕ → bool ≔ [ zero. ↦ false. | suc. n ↦ even n ] in
  >   (even, odd)
  > echo even_odd .even 4
  > echo even_odd .odd 4
  > axiom n : ℕ
  > echo even_odd .even n
  > EOF

  $ narya -v even-odd.ny
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/even-odd.ny
   3 | def even_odd : sig ( even : ℕ → bool, odd : ℕ → bool) ≔
     ^ sig encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant even_odd defined
  
  true.
    : bool
  
  false.
    : bool
  
   ￫ info[I0001]
   ￮ axiom n assumed
  
  even_odd._even n
    : bool
  

In a hole, a let-rec-bound variable whose value is its metavariable is displayed as that variable.

  $ narya -v -e 'def bool : Type ≔ data [ false. | true. ]  def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]' -e 'def J (A : Type) (a : A) : A → Type ≔ data [ rfl. : J A a a ]' -e 'def eo (m : ℕ) : bool ≔ let rec even : ℕ → bool ≔ [ zero. ↦ true. | suc. n ↦ odd n ] and odd : ℕ → bool ≔ [ zero. ↦ false. | suc. n ↦ even n ] in ((p ↦ true.) : J bool (even m) (odd m) → bool) ?'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant J defined
  
   ￫ info[I0000]
   ￮ constant eo defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     m : ℕ
     even ≔ eo._even : ℕ → bool
     odd ≔ eo._odd : ℕ → bool
     ----------------------------------------------------------------------
     J bool (even m) (odd m)
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

In a higher field of a let-rec-bound codatatype, the context is degenerated, including the variable bound to the codatatype itself.

  $ narya -e 'option parametric p (rel, Br) ≔ 2' -v -e 'def foo : Type ≔ let rec T : Type ≔ codata [ x .f.p : ? ] in T'
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0000]
   ￮ constant foo defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     T.0 ≔ foo._T : Type
     T.1 ≔ foo._T : Type
     T.2 ≔ rel foo._T : Type⁽ᵖ⁾ foo._T foo._T
     x.0 : foo._T
     x.1 : foo._T
     x.2 : rel foo._T x.0 x.1
     ----------------------------------------------------------------------
     Type
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

In a hole in the definition of a let-rec variable, the other variables of its block, which refer directly to their metavariables, are also displayed as themselves.

  $ narya -v -e 'def bool : Type ≔ data [ false. | true. ]  def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]' -e 'def J (A : Type) (a : A) : A → Type ≔ data [ rfl. : J A a a ]' -e 'def eo (m : ℕ) : bool ≔ let rec even : ℕ → bool ≔ [ zero. ↦ true. | suc. n ↦ ((p ↦ odd n) : J bool (even n) (odd m) → bool) ? ] and odd : ℕ → bool ≔ [ zero. ↦ false. | suc. n ↦ even n ] in even m'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant J defined
  
   ￫ info[I0000]
   ￮ constant eo defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     m : ℕ
     even ≔ eo._even : ℕ → bool
     odd ≔ eo._odd : ℕ → bool
     n : ℕ
     𝑥 ≔ suc. n : ℕ (not in scope)
     ----------------------------------------------------------------------
     J bool (even n) (odd m)
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

The variables of a let-rec can have parameters.

  $ narya -v -e 'def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]' -e 'def plus (x y : ℕ) : ℕ ≔ let rec plus (x y : ℕ) : ℕ ≔ match y [ zero. ↦ x | suc. y ↦ suc. (plus x y) ] in plus x y' -e 'echo plus 2 3'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant plus defined
  
  5
    : ℕ
  

This includes mutual ones, where only some may have parameters, and later types can depend on earlier variables.

  $ narya -v -e 'def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]' -e 'def half (n : ℕ) : ℕ ≔ let rec up (n : ℕ) : ℕ ≔ match n [ zero. ↦ zero. | suc. n ↦ suc. (down n) ] and down : ℕ → ℕ ≔ [ zero. ↦ zero. | suc. n ↦ up n ] in up n' -e 'echo half 5' -e 'echo let rec T (n : ℕ) : Type ≔ ℕ and f (n : ℕ) : T n ≔ n in f 3'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant half defined
  
  3
    : ℕ
  
  3
    : ℕ
  

All the variables of a mutual let-rec can have parameters.

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]' -e 'def half (n : ℕ) : ℕ ≔ let rec up (n : ℕ) : ℕ ≔ match n [ zero. ↦ zero. | suc. n ↦ suc. (down n) ] and down (n : ℕ) : ℕ ≔ match n [ zero. ↦ zero. | suc. n ↦ up n ] in up n' -e 'echo half 5' -e 'echo half 4'
  3
    : ℕ
  
  2
    : ℕ
  

They must still have types.

  $ narya -e 'axiom A : Type' -e 'axiom a : A' -e 'echo let rec f (x : A) ≔ x in f a'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo let rec f (x : A) ≔ x in f a
     ^ parse error: invalid syntax
  
  [1]

Like other let-recs, they can't be modal.

  $ narya -e 'option modal ≔ spatial' -e 'def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]' -e 'echo let rec f (x : ℕ) :♭| ℕ ≔ x in f 1'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo let rec f (x : ℕ) :♭| ℕ ≔ x in f 1
     ^ parse error: invalid syntax
  
  [1]
