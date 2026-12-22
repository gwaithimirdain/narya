Degeneracy names other than "sym" can take the type of their argument first, in braces.

  $ narya degtype.ny
  refl 3
    : ℕ⁽ᵉ⁾ 3 3
  
  refl 1
    : ℕ⁽ᵉ⁾ 1 1
  
  (refl a, ap f (refl a))
    : Prod⁽ᵉ⁾ (Id A) (Id B) (a, f a) (a, f a)
  
  refl a
    : Id A a a
  
  refl 3
    : ℕ⁽ᵉ⁾ 3 3
  
  ap f a2
    : Id B (f a0) (f a1)
  
  ap f a2
    : Id B (f a0) (f a1)
  
  ap f a2
    : Id B (f a0) (f a1)
  
  ap f a2
    : Id B (f a0) (f a1)
  
  ap f (refl a)
    : Id B (f a) (f a)
  
  Id A a0 a1
    : Type
  
  Id B (f a0) (f a1)
    : Type
  
  3⁽ᵉᵉ⁾
    : ℕ⁽ᵉᵉ⁾ {3} {3} (refl 3) {3} {3} (refl 3) (refl 3) (refl 3)
  
  refl a2
    : A⁽ᵉᵉ⁾ (refl a0) (refl a1) a2 a2
  

The argument is checked against the type, and must be there

  $ cat >pre.ny <<EOF
  > axiom A : Type
  > axiom B : Type
  > axiom a : A
  > EOF

  $ narya pre.ny -e 'echo refl {B} a'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | echo refl {B} a
     ^ term synthesized type
         A
       but is being checked against type
         B
       unequal head constants:
         A
       does not equal
         B
  
  [1]

  $ narya pre.ny -e 'echo refl {a} a'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | echo refl {a} a
     ^ term synthesized type
         A
       but is being checked against type
         Type
       unequal head terms:
         A
       does not equal
         Type
  
  [1]

  $ narya pre.ny -e 'echo refl {A}'
   ￫ error[E0600]
   ￭ command-line exec string
   1 | echo refl {A}
     ^ missing argument for degeneracy refl
  
  [1]

  $ narya pre.ny -e 'echo refl {A} {a} a'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo refl {A} {a} a
     ^ parse error: invalid braces
  
  [1]

  $ narya pre.ny -e 'echo sym {Id (Id A) (refl a) (refl a) (refl a) (refl a)} (refl (refl a))'
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo sym {Id (Id A) (refl a) (refl a) (refl a) (refl a)} (refl (refl a))
     ^ parse error: invalid braces
  
  [1]

  $ narya pre.ny -e 'def r : Id A a a ≔ refl {B} a'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def r : Id A a a ≔ refl {B} a
     ^ term synthesized type
         B
       but is being checked against type
         A
       unequal head constants:
         B
       does not equal
         A
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def r : Id A a a ≔ refl {B} a
     ^ term synthesized type
         A
       but is being checked against type
         B
       unequal head constants:
         A
       does not equal
         B
  
  [1]

  $ narya pre.ny -e 'def r : Id A a a ≔ refl {A} _'
   ￫ error[E0100]
   ￭ command-line exec string
   1 | def r : Id A a a ≔ refl {A} _
     ^ unimplemented: unification arguments
  
  [1]

  $ narya pre.ny -e 'def r : Id A a a ≔ refl (_ : A)'
   ￫ error[E0100]
   ￭ command-line exec string
   1 | def r : Id A a a ≔ refl (_ : A)
     ^ unimplemented: unification arguments
  
  [1]

With other directions and modalities

  $ narya -e 'option parametric p (rel, Br) ≔ 2 axiom A : Type axiom a : A echo rel {A} a echo Br {Type} A a a'
  rel a
    : Br A a a
  
  Br A a a
    : Type
  

  $ narya -e 'option parametric p (rel, Br) ≔ 1 (external) and modal ≔ coreflection (discrete ≔ p) def U : Type ≔ data [ u. ] echo rel {U} u.'
  u.
    : U⁽ᵖ⁾ u.
  

  $ narya -e 'option parametric p (rel, Br) ≔ 1 (external) and modal ≔ coreflection (discrete ≔ p) def f (X : Type) (x : X) : Type ≔ let y ≔ rel {X} x in X'
   ￫ error[E1705]
   ￭ command-line exec string
   1 | option parametric p (rel, Br) ≔ 1 (external) and modal ≔ coreflection (discrete ≔ p) def f (X : Type) (x : X) : Type ≔ let y ≔ rel {X} x in X
     ^ use of id variable behind △□ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | option parametric p (rel, Br) ≔ 1 (external) and modal ≔ coreflection (discrete ≔ p) def f (X : Type) (x : X) : Type ≔ let y ≔ rel {X} x in X
     ^ use of id variable behind △□ lock requires a key
  
  [1]

  $ narya -e 'option parametric p (rel, Br) ≔ 1 (external) and modal ≔ coreflection (discrete ≔ p) def f (X : Type) (x : X) : Type ≔ let y ≔ rel (x : X) in X'
   ￫ error[E1705]
   ￭ command-line exec string
   1 | option parametric p (rel, Br) ≔ 1 (external) and modal ≔ coreflection (discrete ≔ p) def f (X : Type) (x : X) : Type ≔ let y ≔ rel (x : X) in X
     ^ use of id variable behind △□ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | option parametric p (rel, Br) ≔ 1 (external) and modal ≔ coreflection (discrete ≔ p) def f (X : Type) (x : X) : Type ≔ let y ≔ rel (x : X) in X
     ^ use of id variable behind △□ lock requires a key
  
  [1]

Comments are preserved by the reformatter

  $ narya reformat.ny

  $ cat reformat.ny
  axiom A : Type
  axiom a : A
  def r : Id A a a ≔ refl {` 1 `} { {` 2 `} A {` 3 `} } {` 4 `} a {` 5 `}
  def s : Id A a a ≔ refl ` one
    { ` two
    A ` three
    } ` four
    a

  $ cp reformat.ny again.ny && narya again.ny && diff reformat.ny again.ny
