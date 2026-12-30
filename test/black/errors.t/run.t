  $ narya -v errors.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0001]
   ￮ axiom x assumed
  
   ￫ info[I0001]
   ￮ axiom y assumed
  
   ￫ info[I0001]
   ￮ axiom xy assumed
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant Nat defined
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom s assumed
  
   ￫ info[I0000]
   ￮ constant Gel defined
  
   ￫ info[I0001]
   ￮ axiom A0 assumed
  
   ￫ info[I0001]
   ￮ axiom B0 assumed
  
   ￫ info[I0001]
   ￮ axiom R0 assumed
  
   ￫ info[I0001]
   ￮ axiom A1 assumed
  
   ￫ info[I0001]
   ￮ axiom B1 assumed
  
   ￫ info[I0001]
   ￮ axiom R1 assumed
  
   ￫ info[I0001]
   ￮ axiom A2 assumed
  
   ￫ info[I0001]
   ￮ axiom B2 assumed
  
   ￫ info[I0001]
   ￮ axiom R2 assumed
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
   ￫ info[I0001]
   ￮ axiom b0 assumed
  
   ￫ info[I0001]
   ￮ axiom b1 assumed
  
   ￫ info[I0001]
   ￮ axiom b2 assumed
  
   ￫ info[I0001]
   ￮ axiom r0 assumed
  
   ￫ info[I0001]
   ￮ axiom r1 assumed
  
   ￫ info[I0001]
   ￮ axiom r2 assumed
  
   ￫ info[I0000]
   ￮ constant r2ty defined
  
   ￫ info[I0000]
   ￮ constant symr2ty defined
  
   ￫ info[I0001]
   ￮ axiom gg assumed
  
   ￫ info[I0001]
   ￮ axiom gg' assumed
  
   ￫ info[I0001]
   ￮ axiom af assumed
  
   ￫ info[I0000]
   ￮ constant Stream defined
  
   ￫ info[I0000]
   ￮ constant zeros defined
  
   ￫ info[I0001]
   ￮ axiom idz assumed
  
  $ narya errors.ny -e "echo a : Type"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | echo a : Type
     ^ term synthesized type
         A
       but is being checked against type
         Type
       unequal head terms:
         A
       does not equal
         Type
  
  [1]
  $ narya errors.ny -e "echo (rel f {a})"
   ￫ error[E0502]
   ￭ command-line exec string
   1 | echo (rel f {a})
     ^ not enough arguments for a higher-dimensional function application
  
  [1]

  $ narya errors.ny -e "echo (rel f {a} {a})"
   ￫ error[E0502]
   ￭ command-line exec string
   1 | echo (rel f {a} {a})
     ^ not enough arguments for a higher-dimensional function application
  
  [1]
  $ narya errors.ny -e "echo (rel f (rel a) a)"
   ￫ error[E0701]
   ￭ command-line exec string
   1 | echo (rel f (rel a) a)
     ^ attempt to apply/instantiate
         rel f (rel a)
       of type
         Br A (f a) (f a)
       which is not a function-type or universe
  
  [1]

  $ narya errors.ny -e "echo (Br A a)"
   ￫ error[E0503]
   ￭ command-line exec string
   1 | echo (Br A a)
     ^ not enough arguments to instantiate a higher-dimensional type
  
  [1]
  $ narya errors.ny -e "echo ((x |-> x) : Br (A -> A) f f)"
   ￫ error[E0702]
   ￭ command-line exec string
   1 | echo ((x |-> x) : Br (A -> A) f f)
     ^ unexpected explicit abstraction: expecting implicit variable
  
  [1]
  $ narya errors.ny -e "echo (({x} {y} |-> x) : Br (A -> A) f f)"
   ￫ error[E0501]
   ￭ command-line exec string
   1 | echo (({x} {y} |-> x) : Br (A -> A) f f)
     ^ not enough non-cube variables for higher-dimensional abstraction: need 1 more
  
  [1]
  $ narya errors.ny -e "echo (({x0} {x1} x2 x3 ↦ rel f x0 x1 x2) : Br (A -> A) f f)"
   ￫ error[E0700]
   ￭ command-line exec string
   1 | echo (({x0} {x1} x2 x3 ↦ rel f x0 x1 x2) : Br (A -> A) f f)
     ^ checking abstraction against non-function type Br A (f x0) (f x1)
  
  [1]
  $ narya errors.ny -e "echo (rel (x |-> x))"
   ￫ error[E0400]
   ￭ command-line exec string
   1 | echo (rel (x |-> x))
     ^ non-synthesizing term in synthesizing position (argument of degeneracy)
  
  [1]
  $ narya errors.ny -e "echo rel"
   ￫ error[E0600]
   ￭ command-line exec string
   1 | echo rel
     ^ missing argument for degeneracy rel
  
  [1]
  $ narya errors.ny -e "echo (sym f)"
   ￫ error[E0601]
   ￭ command-line exec string
   1 | echo (sym f)
     ^ insufficient dimension for argument of degeneracy 'sym':
        0 has fewer than 2 directions
  
  [1]
  $ narya errors.ny -e "echo (sym a2)"
   ￫ error[E0601]
   ￭ command-line exec string
   1 | echo (sym a2)
     ^ insufficient dimension for argument of degeneracy 'sym':
        p has fewer than 2 directions
  
  [1]
  $ narya errors.ny -e "echo g"
   ￫ error[E0300]
   ￭ command-line exec string
   1 | echo g
     ^ unbound variable: g
  
  [1]
  $ narya errors.ny -e "echo (a : Br A)"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | echo (a : Br A)
     ^ term synthesized type
         Type⁽ᵖ⁾ A A
       but is being checked against type
         Type
       unequal head terms:
         Type⁽ᵖ⁾
       does not equal
         Type
  
  [1]
  $ narya errors.ny -e "echo (a : Br (Br A) (rel a) (rel a))"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | echo (a : Br (Br A) (rel a) (rel a))
     ^ term synthesized type
         Type⁽ᵖ⁾ (Br A a a) (Br A a a)
       but is being checked against type
         Type
       unequal head terms:
         Type⁽ᵖ⁾
       does not equal
         Type
  
  [1]
  $ narya errors.ny -e "def q := Br Type A (Br A)"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def q := Br Type A (Br A)
     ^ term synthesized type
         Type⁽ᵖ⁾ A A
       but is being checked against type
         Type
       unequal head terms:
         Type⁽ᵖ⁾
       does not equal
         Type
  
  [1]
  $ narya errors.ny -e "f (x"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | f (x
     ^ parse error: invalid syntax
  
  [1]

  $ narya errors.ny -e ".fst x"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | .fst x
     ^ parse error: invalid syntax
  
  [1]
  $ narya errors.ny -e "echo (x |-> x .fs.t y)"
   ￫ error[E0203]
   ￭ command-line exec string
   1 | echo (x |-> x .fs.t y)
     ^ invalid field name: .fs.t
  
  [1]
  $ narya errors.ny -e "echo (f (con.str. x))"
   ￫ error[E0100]
   ￭ command-line exec string
   1 | echo (f (con.str. x))
     ^ unimplemented: higher constructors
  
  [1]

Invalid constructor names

  $ narya -e 'echo _a.'
   ￫ error[E0204]
   ￭ command-line exec string
   1 | echo _a.
     ^ invalid constructor name: _a.
  
  [1]

  $ narya -e 'echo a.b.c.'
   ￫ error[E0204]
   ￭ command-line exec string
   1 | echo a.b.c.
     ^ invalid constructor name: a.b.c.
  
  [1]

  $ narya -e 'echo a..'
   ￫ error[E0204]
   ￭ command-line exec string
   1 | echo a..
     ^ invalid constructor name: a..
  
  [1]

  $ narya -e 'echo .a.'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo .a.
     ^ parse error: invalid identifier
  
  [1]

  $ narya errors.ny -e "echo (x |-> f 0.1.2 x)"
   ￫ error[E0205]
   ￭ command-line exec string
   1 | echo (x |-> f 0.1.2 x)
     ^ invalid numeral: 0.1.2
  
   ￫ error[E0400]
   ￮ non-synthesizing term in synthesizing position (argument of echo)
  
  [1]
  $ narya errors.ny -e "echo (let x.y ≔ z in w)"
   ￫ error[E0202]
   ￭ command-line exec string
   1 | echo (let x.y ≔ z in w)
     ^ invalid local variable name: x.y
  
  [1]
  $ narya errors.ny -e "echo (x.y ↦ z)"
   ￫ error[E0202]
   ￭ command-line exec string
   1 | echo (x.y ↦ z)
     ^ invalid local variable name: x.y
  
  [1]
  $ narya errors.ny -e "echo (a x.y b ↦ z)"
   ￫ error[E0202]
   ￭ command-line exec string
   1 | echo (a x.y b ↦ z)
     ^ invalid local variable name: x.y
  
  [1]
  $ narya errors.ny -e "echo (_x ↦ Type)"
   ￫ error[E0202]
   ￭ command-line exec string
   1 | echo (_x ↦ Type)
     ^ invalid local variable name: _x
  
  [1]
  $ narya errors.ny -e "echo (let _x ≔ Type in _x)"
   ￫ error[E0202]
   ￭ command-line exec string
   1 | echo (let _x ≔ Type in _x)
     ^ invalid local variable name: _x
  
  [1]
  $ narya errors.ny -e "echo (_x : Type) → Type"
   ￫ error[E0202]
   ￭ command-line exec string
   1 | echo (_x : Type) → Type
     ^ invalid local variable name: _x
  
  [1]
  $ narya errors.ny -e "echo (X ↦ match X [ _y ↦ _y ]) : Type → Type"
   ￫ error[E0202]
   ￭ command-line exec string
   1 | echo (X ↦ match X [ _y ↦ _y ]) : Type → Type
     ^ invalid local variable name: _y
  
  [1]
  $ narya errors.ny -e "def f (_x : Type) : Type ≔ _x"
   ￫ error[E0202]
   ￭ command-line exec string
   1 | def f (_x : Type) : Type ≔ _x
     ^ invalid local variable name: _x
  
  [1]
  $ narya errors.ny -e "axiom _x : Type"
   ￫ error[E2101]
   ￭ command-line exec string
   1 | axiom _x : Type
     ^ invalid constant name: _x
  
  [1]
  $ narya errors.ny -e "axiom a._b : Type"
   ￫ error[E2101]
   ￭ command-line exec string
   1 | axiom a._b : Type
     ^ invalid constant name: a._b
  
  [1]
  $ narya errors.ny -e "section _s ≔"
   ￫ error[E2601]
   ￭ command-line exec string
   1 | section _s ≔
     ^ invalid section name: _s
  
  [1]
  $ narya errors.ny -e "echo (↦ z)"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo (↦ z)
     ^ parse error: invalid syntax
  
  [1]
  $ narya errors.ny -e "echo ((f x) y ↦ z)"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo ((f x) y ↦ z)
     ^ parse error: invalid variable
  
  [1]
  $ narya errors.ny -e "echo _"
   ￫ error[E0100]
   ￭ command-line exec string
   1 | echo _
     ^ unimplemented: unification arguments
  
  [1]
  $ narya errors.ny -e "echo (( fst ≔ a, fst ≔ a, snd ≔ s .snd ) : Σ A B)"
   ￫ error[E0904]
   ￭ command-line exec string
   1 | echo (( fst ≔ a, fst ≔ a, snd ≔ s .snd ) : Σ A B)
     ^ record field 'fst' appears more than once in tuple
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | echo (( fst ≔ a, fst ≔ a, snd ≔ s .snd ) : Σ A B)
     ^ term synthesized type
         B (s .fst)
       but is being checked against type
         B a
       unequal head constants:
         s
       does not equal
         a
  
  [1]
  $ narya errors.ny -e "echo ( (x) ≔ a )"
   ￫ error[E0905]
   ￭ command-line exec string
   1 | echo ( (x) ≔ a )
     ^ invalid field in tuple
  
  [1]
  $ narya errors.ny -e "echo ([ _ ↦ a ])"
   ￫ error[E0400]
   ￮ non-synthesizing term in synthesizing position (argument of echo)
  
  [1]
  $ narya errors.ny -e "echo ([ (x) ↦ a ])"
   ￫ error[E0400]
   ￮ non-synthesizing term in synthesizing position (argument of echo)
  
  [1]
  $ narya errors.ny -e "echo ([ | | .head |-> 0 | .tail |-> f ])"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo ([ | | .head |-> 0 | .tail |-> f ])
     ^ parse error: invalid syntax
  
  [1]
  $ narya errors.ny -e "echo (( fst ≔ a ) : Σ A B)"
   ￫ error[E0902]
   ￭ command-line exec string
   1 | echo (( fst ≔ a ) : Σ A B)
     ^ record field 'snd' missing in tuple
  
  [1]
  $ narya errors.ny -e "echo (( fst ≔ a ) : A)"
   ￫ error[E0900]
   ￭ command-line exec string
   1 | echo (( fst ≔ a ) : A)
     ^ checking tuple against non-record type A
  
  [1]
  $ narya errors.ny -e "echo (( fst ≔ a ) : ℕ)"
   ￫ error[E0900]
   ￭ command-line exec string
   1 | echo (( fst ≔ a ) : ℕ)
     ^ checking tuple against non-record type ℕ
  
  [1]
  $ narya errors.ny -e "echo (s .third)"
   ￫ error[E0800]
   ￭ command-line exec string
   1 | echo (s .third)
     ^ record type Σ has no field named third
  
  [1]
  $ narya errors.ny -e "echo (zero. : Σ A B)"
   ￫ error[E1000]
   ￭ command-line exec string
   1 | echo (zero. : Σ A B)
     ^ non-datatype Σ A B has no constructor named zero
  
  [1]
  $ narya errors.ny -e "echo (two. : ℕ)"
   ￫ error[E1000]
   ￭ command-line exec string
   1 | echo (two. : ℕ)
     ^ datatype ℕ has no constructor named two
  
  [1]
  $ narya errors.ny -e "echo ((zero. a) : ℕ)"
   ￫ error[E1001]
   ￭ command-line exec string
   1 | echo ((zero. a) : ℕ)
     ^ too many arguments to constructor zero (1 extra)
  
  [1]
  $ narya errors.ny -e "echo ((suc. ) : ℕ)"
   ￫ error[E1001]
   ￭ command-line exec string
   1 | echo ((suc. ) : ℕ)
     ^ not enough arguments to constructor suc (need 1 more)
  
  [1]
  $ narya errors.ny -e "echo ((ungel ≔ r2) : symr2ty)"
   ￫ error[E0901]
   ￭ command-line exec string
   1 | echo ((ungel ≔ r2) : symr2ty)
     ^ can't check a tuple against a record Gel with a nonidentity degeneracy applied
  
  [1]
  $ narya errors.ny -e "echo (gg' .ungel)"
   ￫ error[E0800]
   ￭ command-line exec string
   1 | echo (gg' .ungel)
     ^ record type with a nonidentity degeneracy applied is no longer a record, hence has no field named ungel
  
  [1]
  $ narya errors.ny -e "echo ((x ↦ x.0) : A -> A)"
   ￫ error[E0506]
   ￭ command-line exec string
   1 | echo ((x ↦ x.0) : A -> A)
     ^ invalid face: variable of dimension 0 has no face '0'
  
  [1]
  $ narya errors.ny -e "echo ((x ⤇ x) : A -> A)"
   ￫ error[E0508]
   ￭ command-line exec string
   1 | echo ((x ⤇ x) : A -> A)
     ^ cube abstraction not allowed for zero-dimensional function
  
  [1]
  $ narya errors.ny -e "echo ((x ↦ x) : Br (A→A) f f)"
   ￫ error[E0702]
   ￭ command-line exec string
   1 | echo ((x ↦ x) : Br (A→A) f f)
     ^ unexpected explicit abstraction: expecting implicit variable
  
  [1]
  $ narya errors.ny -e "echo ((a x ⤇ rel f {x.0} {x.1} x.2) : A → Br (A→A) f f)"
   ￫ error[E0508]
   ￭ command-line exec string
   1 | echo ((a x ⤇ rel f {x.0} {x.1} x.2) : A → Br (A→A) f f)
     ^ cube abstraction not allowed for zero-dimensional function
  
   ￫ error[E0509]
   ￭ command-line exec string
   1 | echo ((a x ⤇ rel f {x.0} {x.1} x.2) : A → Br (A→A) f f)
     ^ previous variable
     ^ can't combine cube abstractions of different dimensions: 0 ≠ p
  
  [1]
  $ narya errors.ny -e "echo ((x ↦ x ⤇ x) : A → Br (A→A) f f)"
   ￫ error[E0401]
   ￭ command-line exec string
   1 | echo ((x ↦ x ⤇ x) : A → Br (A→A) f f)
     ^ term synthesized type
         Br A x′.0 x′.1
       but is being checked against type
         Br A (f x′.0) (f x′.1)
       unequal head terms:
         x′.0
       does not equal
         f
  
  [1]
  $ narya errors.ny -e "echo ((a x ⤇ rel af {a.0} {a.1} a.2 {x.00} {x.01} {x.02} {x.10} {x.11} {x.12} {x.20} {x.21} x.22) : Br (A → Br (A→A) f f) af af)"
   ￫ error[E0509]
   ￭ command-line exec string
   1 | echo ((a x ⤇ rel af {a.0} {a.1} a.2 {x.00} {x.01} {x.02} {x.10} {x.11} {x.12} {x.20} {x.21} x.22) : Br (A → Br (A→A) f f) af af)
     ^ previous variable
     ^ can't combine cube abstractions of different dimensions: p ≠ pp
  
  [1]
  $ narya errors.ny -e "echo ((n0 n1 n2 ↦ match n2 [ zero. ↦ zero. | suc. n ↦ suc. n.2 ]) : (n0 n1 : ℕ) → Br ℕ n0 n1 → Br ℕ n0 n1)"
   ￫ error[E0510]
   ￭ command-line exec string
   1 | echo ((n0 n1 n2 ↦ match n2 [ zero. ↦ zero. | suc. n ↦ suc. n.2 ]) : (n0 n1 : ℕ) → Br ℕ n0 n1 → Br ℕ n0 n1)
     ^ p-dimensional match requires cube abstraction
  
  [1]
  $ narya errors.ny -e "echo ((n0 n1 n2 ↦ match n2 [ zero. ⤇ zero. | suc. n ↦ suc. n.2 ]) : (n0 n1 : ℕ) → Br ℕ n0 n1 → Br ℕ n0 n1)"
   ￫ error[E0510]
   ￭ command-line exec string
   1 | echo ((n0 n1 n2 ↦ match n2 [ zero. ⤇ zero. | suc. n ↦ suc. n.2 ]) : (n0 n1 : ℕ) → Br ℕ n0 n1 → Br ℕ n0 n1)
     ^ p-dimensional match requires cube abstraction
  
  [1]
  $ narya errors.ny -e "echo ([ .head ⤇ 0 | .tail ↦ zeros ] : Stream ℕ)"
   ￫ error[E0508]
   ￭ command-line exec string
   1 | echo ([ .head ⤇ 0 | .tail ↦ zeros ] : Stream ℕ)
     ^ cube abstraction not allowed for zero-dimensional comatch
  
  [1]
  $ narya errors.ny -e "echo ([ .head ↦ 0 | .tail ⤇ zeros ] : Stream ℕ)"
   ￫ error[E0508]
   ￭ command-line exec string
   1 | echo ([ .head ↦ 0 | .tail ⤇ zeros ] : Stream ℕ)
     ^ cube abstraction not allowed for zero-dimensional comatch
  
  [1]
  $ narya errors.ny -e "echo x y {\` unterminated block comment"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo x y {` unterminated block comment‹EOF›
     ^ parse error: invalid syntax
  
  [1]

A canonical type is checked against something that is not a universe

  $ cat >nonuniverse.ny <<EOF
  > axiom A : Type
  > def B : A ≔ sig ( fst : A )
  > def C : A ≔ sig ( x .fst : A )
  > def D : A ≔ codata [ x .fst : A ]
  > def E : A ≔ data [ c. ]
  > EOF

  $ narya nonuniverse.ny
   ￫ error[E1500]
   ￭ $TESTCASE_ROOT/nonuniverse.ny
   2 | def B : A ≔ sig ( fst : A )
     ^ checking record type at non-universe A
  
   ￫ error[E1500]
   ￭ $TESTCASE_ROOT/nonuniverse.ny
   3 | def C : A ≔ sig ( x .fst : A )
     ^ checking record type at non-universe A
  
   ￫ error[E1500]
   ￭ $TESTCASE_ROOT/nonuniverse.ny
   4 | def D : A ≔ codata [ x .fst : A ]
     ^ checking codatatype at non-universe A
  
   ￫ error[E1500]
   ￭ $TESTCASE_ROOT/nonuniverse.ny
   5 | def E : A ≔ data [ c. ]
     ^ checking datatype at non-universe A
  
  [1]
