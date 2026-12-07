Strictly positive datatypes are accepted without comment.

  $ narya -v positivity.ny
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant List defined
  
   ￫ info[I0000]
   ￮ constant Bool defined
  
   ￫ info[I0000]
   ￮ constant Tree defined
  
   ￫ info[I0000]
   ￮ constant W defined
  
   ￫ info[I0000]
   ￮ constant Ord defined
  
   ￫ info[I0000]
   ￮ constants defined mutually:
       Even
       Odd
  
   ￫ info[I0000]
   ￮ constant T defined
  
   ￫ info[I0000]
   ￮ constants defined mutually:
       U
       El
  

A recursive occurrence in the domain of a function-type is an error.

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : D → ℕ) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : D → ℕ) ]
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : (D → ℕ) → ℕ) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : (D → ℕ) → ℕ) ]
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : (ℕ → D) → ℕ) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : (ℕ → D) → ℕ) ]
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

The same goes for higher-dimensional function-types.

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ z. | c. (_ : {x₀ x₁ : D} (x₂ : Id D x₀ x₁) →⁽ᵉ⁾ Id ℕ zero. zero.) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ z. | c. (_ : {x₀ x₁ : D} (x₂ : Id D x₀ x₁) →⁽ᵉ⁾ Id ℕ zero. zero.) ]
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def C : Type ≔ codata [ x .f : {y₀ y₁ : C} (y₂ : Id C y₀ y₁) →⁽ᵉ⁾ Id ℕ zero. zero. ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def C : Type ≔ codata [ x .f : {y₀ y₁ : C} (y₂ : Id C y₀ y₁) →⁽ᵉ⁾ Id ℕ zero. zero. ]
     ^ type C is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -v -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ z. | c. (_ : {x₀ x₁ : ℕ} (x₂ : Id ℕ x₀ x₁) →⁽ᵉ⁾ Id D z. z.) ] def E : Type ≔ data [ z. | c. (f g : ℕ → E) (_ : ((x : Id ℕ) ⇒ Id E) f g) ]'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant D defined
  
   ￫ info[I0000]
   ￮ constant E defined
  

And for modal function-types, while a modal argument is positive.

  $ narya -e 'option modal ≔ spatial def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ z. | c. (_ : (x :♭| D) → ℕ) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | option modal ≔ spatial def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ z. | c. (_ : (x :♭| D) → ℕ) ]
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'option modal ≔ spatial def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ z. | c. (_ :♭| D → ℕ) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | option modal ≔ spatial def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ z. | c. (_ :♭| D → ℕ) ]
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -v -e 'option modal ≔ spatial def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ z. | c. (_ : (x :♭| ℕ) → D) | d. (_ :♭| D) ]'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant D defined
  

Also through a mutual definition, a let-binding, a definition that is not a
datatype, a branch of a case tree, a datatype defined inside a constructor type,
or a let rec.

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : E → ℕ) ] and E : Type ≔ data [ e. (_ : D) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : E → ℕ) ] and E : Type ≔ data [ e. (_ : D) ]
     ^ type E is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ let F ≔ D → ℕ in data [ c. (_ : F) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ let F ≔ D → ℕ in data [ c. (_ : F) ]
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def F : Type ≔ D → ℕ and D : Type ≔ data [ c. (_ : F) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def F : Type ≔ D → ℕ and D : Type ≔ data [ c. (_ : F) ]
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def Bool : Type ≔ data [ true. | false. ] def T (b : Bool) : Type ≔ match b [ false. ↦ data [ c. ] | true. ↦ data [ d. (_ : T true. → ℕ) ] ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def Bool : Type ≔ data [ true. | false. ] def T (b : Bool) : Type ≔ match b [ false. ↦ data [ c. ] | true. ↦ data [ d. (_ : T true. → ℕ) ] ]
     ^ type T is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : data [ d. (_ : D → ℕ) ]) ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : data [ d. (_ : D → ℕ) ]) ]
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def X : Type ≔ let rec D : Type ≔ data [ c. (_ : D → ℕ) ] in D'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def X : Type ≔ let rec D : Type ≔ data [ c. (_ : D → ℕ) ] in D
     ^ type is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

A failed datatype is not defined.

  $ narya -fake-interact 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : D → ℕ) ] axiom d : D'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ error[E1509]
   ￭ command line fake-interact
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : D → ℕ) ] axiom d : D
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
   ￫ error[E0300]
   ￭ command line fake-interact
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : D → ℕ) ] axiom d : D
     ^ unbound variable: D
  

A hole is checked when it is solved, and remains unsolved if that fails.

  $ narya -fake-interact 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : ?) ] solve 0 ≔ D → ℕ solve 0 ≔ ℕ → D'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant D defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     Type
  
   ￫ error[E1509]
   ￭ command line fake-interact
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : ?) ] solve 0 ≔ D → ℕ solve 0 ≔ ℕ → D
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
   ￫ info[I0005]
   ￮ hole solved
  

  $ narya -v -fake-interact 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : ?) ] solve 0 ≔ ℕ → D'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant D defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I0005]
   ￮ hole solved
  

An occurrence that we can't classify yet is reported only as
information (shown with -v): as an argument of
another type family, in an index, or in an argument of a function that the
datatype is defined mutually with, such as in induction-recursion when that
function mentions the datatype.

  $ narya -v -e 'def List (A : Type) : Type ≔ data [ nil. | cons. (_ : A) (_ : List A) ] def Rose : Type ≔ data [ node. (_ : List Rose) ]'
   ￫ info[I0000]
   ￮ constant List defined
  
   ￫ info[I1510]
   ￭ command-line exec string
   1 | def List (A : Type) : Type ≔ data [ nil. | cons. (_ : A) (_ : List A) ] def Rose : Type ≔ data [ node. (_ : List Rose) ]
     ^ can't yet check that type Rose is strictly positive (or that a function it uses terminates)
  
   ￫ info[I0000]
   ￮ constant Rose defined
  

  $ narya -v -e 'def List (A : Type) : Type ≔ data [ nil. | cons. (_ : A) (_ : List A) ] def D : Type ≔ data [ c. (_ : List D → D) ]'
   ￫ info[I0000]
   ￮ constant List defined
  
   ￫ info[I1510]
   ￭ command-line exec string
   1 | def List (A : Type) : Type ≔ data [ nil. | cons. (_ : A) (_ : List A) ] def D : Type ≔ data [ c. (_ : List D → D) ]
     ^ can't yet check that type D is strictly positive (or that a function it uses terminates)
  
   ￫ info[I0000]
   ￮ constant D defined
  

  $ narya -v -e 'def D (A : Type) : Type ≔ data [ c. (_ : D (D A)) ]'
   ￫ info[I1510]
   ￭ command-line exec string
   1 | def D (A : Type) : Type ≔ data [ c. (_ : D (D A)) ]
     ^ can't yet check that type D is strictly positive (or that a function it uses terminates)
  
   ￫ info[I0000]
   ￮ constant D defined
  

  $ narya -v -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def U : Type ≔ data [ u. | pi. (A : U) (B : El A → U) ] and El (X : U) : Type ≔ match X [ u. ↦ U | pi. A B ↦ (x : El A) → El (B x) ]'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I1510]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def U : Type ≔ data [ u. | pi. (A : U) (B : El A → U) ] and El (X : U) : Type ≔ match X [ u. ↦ U | pi. A B ↦ (x : El A) → El (B x) ]
     ^ can't yet check that type U is strictly positive (or that a function it uses terminates)
  
   ￫ info[I0000]
   ￮ constants defined mutually:
       U
       El
  

Recursive functions that don't involve a datatype are not checked.

  $ narya -v -fake-interact 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def plus (x y : ℕ) : ℕ ≔ match y [ zero. ↦ x | suc. z ↦ ? ] solve 0 ≔ suc. (plus x z)'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant plus defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     x : ℕ
     z : ℕ
     y ≔ suc. z : ℕ
     ----------------------------------------------------------------------
     ℕ
  
   ￫ info[I0005]
   ￮ hole solved
  

Codatatypes and record types are checked too, with their field types treated
like constructor argument types.

  $ narya -v -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def Stream (A : Type) : Type ≔ codata [ x .head : A | x .tail : Stream A ] def C : Type ≔ codata [ x .f : ℕ → C ] def S : Type ≔ codata [ (x : S) .head : ℕ | x .tail : S ] def D : Type ≔ data [ z. | c. (_ : R) ] and R : Type ≔ sig ( a : D, b : D )'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant Stream defined
  
   ￫ info[I0000]
   ￮ constant C defined
  
   ￫ info[I0000]
   ￮ constant S defined
  
   ￫ info[I0000]
   ￮ constants defined mutually:
       D
       R
  

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def C : Type ≔ codata [ x .f : C → ℕ ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def C : Type ≔ codata [ x .f : C → ℕ ]
     ^ type C is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def R : Type ≔ sig ( f : R → ℕ )'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def R : Type ≔ sig ( f : R → ℕ )
     ^ type R is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : R) ] and R : Type ≔ sig ( f : D → ℕ )'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ c. (_ : R) ] and R : Type ≔ sig ( f : D → ℕ )
     ^ type D is not strictly positive: it occurs recursively in the domain of a function-type
  
  [1]

  $ narya -e 'def List (A : Type) : Type ≔ data [ nil. | cons. (_ : A) (_ : List A) ] def R : Type ≔ sig ( l : List R )'

A record type can't be recursive, except through a datatype or codatatype.

  $ narya -e 'def R : Type ≔ sig ( x : R )'
   ￫ error[E1511]
   ￭ command-line exec string
   1 | def R : Type ≔ sig ( x : R )
     ^ record type R is recursive, other than through a datatype or codatatype
  
  [1]

  $ narya -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def R : Type ≔ sig ( x : ℕ, f : ℕ → R )'
   ￫ error[E1511]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def R : Type ≔ sig ( x : ℕ, f : ℕ → R )
     ^ record type R is recursive, other than through a datatype or codatatype
  
  [1]

  $ narya -e 'def R : Type ≔ sig ( x : S ) and S : Type ≔ sig ( y : R )'
   ￫ error[E1511]
   ￭ command-line exec string
   1 | def R : Type ≔ sig ( x : S ) and S : Type ≔ sig ( y : R )
     ^ record type R is recursive, other than through a datatype or codatatype
  
  [1]

  $ narya -e 'def F : Type ≔ R and R : Type ≔ sig ( x : F )'
   ￫ error[E1511]
   ￭ command-line exec string
   1 | def F : Type ≔ R and R : Type ≔ sig ( x : F )
     ^ record type R is recursive, other than through a datatype or codatatype
  
  [1]

  $ narya -v -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def D : Type ≔ data [ z. | c. (_ : R) ] and R : Type ≔ sig ( a : D, b : D ) def C : Type ≔ codata [ x .f : R2 ] and R2 : Type ≔ sig ( a : C, b : ℕ )'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constants defined mutually:
       D
       R
  
   ￫ info[I0000]
   ￮ constants defined mutually:
       C
       R2
  

A family of record types defined by recursion, or a recursive occurrence inside
another type family, is reported only as information.

  $ narya -v -e 'def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def Covec (A : Type) (n : ℕ) : Type ≔ match n [ zero. ↦ sig () | suc. n ↦ sig ( car : A, cdr : Covec A n ) ]'
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I1512]
   ￭ command-line exec string
   1 | def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ] def Covec (A : Type) (n : ℕ) : Type ≔ match n [ zero. ↦ sig () | suc. n ↦ sig ( car : A, cdr : Covec A n ) ]
     ^ can't yet check that record type Covec is not recursive (or that a function it uses terminates)
  
   ￫ info[I0000]
   ￮ constant Covec defined
  
