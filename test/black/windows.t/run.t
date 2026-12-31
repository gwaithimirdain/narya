Composition of modal operators is preserved up to isomorphism:

  $ narya -v compose.ny
   ￫ info[I0100]
   ￮ options set: modal ≔ composable functors
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ▱ defined
  
   ￫ info[I0000]
   ￮ constant ▱○ defined
  
   ￫ info[I0000]
   ￮ constant colax defined
  
   ￫ info[I0000]
   ￮ constant lax defined
  
   ￫ info[I0000]
   ￮ constant lax′ defined
  
   ￫ info[I0000]
   ￮ constant lax″ defined
  
   ￫ info[I0000]
   ￮ constant lax∘colax defined
  
   ￫ info[I0000]
   ￮ constant colax∘lax defined
  

Matching with a window modality other than the variable's annotation doesn't refine, and requires a key relating them:

  $ narya -v compose.ny -e "def fwd2 (X :▱○| AType) (u : ▱ (○ X)) : ▱○ X ≔ match u [ ▱. y ↦ match (y :▱○| _) [ ○. x ↦ ▱○. x ]]" 2>&1 | sed -n '/hint/,$p'
   ￫ hint[E1101]
   ￭ command-line exec string
   1 | def fwd2 (X :▱○| AType) (u : ▱ (○ X)) : ▱○ X ≔ match u [ ▱. y ↦ match (y :▱○| _) [ ○. x ↦ ▱○. x ]]
     ^ match will not refine the goal or context (window modality isn't discriminee's annotation):
         ▱
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def fwd2 (X :▱○| AType) (u : ▱ (○ X)) : ▱○ X ≔ match u [ ▱. y ↦ match (y :▱○| _) [ ○. x ↦ ▱○. x ]]
     ^ use of ▱ variable behind ▱○ lock requires a key
  

With a unique key, it works:

  $ narya -v -e 'option modal ≔ spatial' -e 'def wrap (A : Type) : Type ≔ data [ w. (a : A) ]' -e 'def e (A :♭| Type) (x :♭| wrap A) (g : (y :♯| A) → A) : A ≔ match (x :♯| _) [ w. a ↦ g a ]'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant wrap defined
  
   ￫ hint[E1101]
   ￭ command-line exec string
   1 | def e (A :♭| Type) (x :♭| wrap A) (g : (y :♯| A) → A) : A ≔ match (x :♯| _) [ w. a ↦ g a ]
     ^ match will not refine the goal or context (window modality isn't discriminee's annotation):
         ♭
  
   ￫ info[I0000]
   ￮ constant e defined
  

A transparent modal operator preserves the empty type and binary disjoint
unions up to isomorphism:

  $ narya -v preserve.ny
   ￫ info[I0100]
   ￮ options set: modal ≔ functor (transparent ○ ≔ nonrecursive)
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ⊥ defined
  
   ￫ info[I0000]
   ￮ constant ⊥' defined
  
   ￫ info[I0000]
   ￮ constant zfwd defined
  
   ￫ info[I0000]
   ￮ constant zbwd defined
  
   ￫ info[I0000]
   ￮ constant zbwd∘zfwd defined
  
   ￫ info[I0000]
   ￮ constant zfwd∘zbwd defined
  
   ￫ info[I0000]
   ￮ constant sum defined
  
   ￫ info[I0000]
   ￮ constant sum' defined
  
   ￫ info[I0000]
   ￮ constant sfwd defined
  
   ￫ info[I0000]
   ￮ constant sbwd defined
  
   ￫ info[I0000]
   ￮ constant sbwd∘sfwd defined
  
   ￫ info[I0000]
   ￮ constant sfwd∘sbwd defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant R defined
  
   ￫ info[I0000]
   ￮ constants defined mutually:
       X
       Y
  
   ￫ info[I0000]
   ￮ constant ytest defined
  
   ￫ info[I0000]
   ￮ constant V defined
  
   ￫ hint[E1101]
   ￭ $TESTCASE_ROOT/preserve.ny
   80 | | ○. w ↦ match (w :○| _) [ vnil. ↦ ○. (vnil.) ]]
      ^ match will not refine the goal or context (index is not a free variable):
          0
  
   ￫ info[I0000]
   ￮ constant vtest defined
  


An empty (co)match "[]" checked directly against a pi-type can also refute a
modal domain implicitly, with no explicit window syntax, using the domain's
own (possibly nontrivial) modality as the window:

  $ narya preserve.ny -e "def zfwd3 : (x :○| ⊥) → ⊥' ≔ []"

  $ narya preserve-higher.ny

Refuting a modal variable with no explicit window uses the variable's own
modality as the window, just as any other match against it does.  This
includes refuting it explicitly in a multiple match, and refuting it
automatically in a missing branch:

  $ narya preserve.ny -e "def B' : CodType ≔ data [ t. | f. ]" -e "def zfwd2 (u : ○ ⊥) : ⊥' ≔ match u [ ○. x ↦ match x [ ] ]" -e "def zfwd4 (u : ○ ⊥) (b : B') : ⊥' ≔ match u, b [ ○. x, t. ↦ . | ○. x, f. ↦ match x, b [ ] ]" -e "def zfwd5 (u : ○ ⊥) (b : B') : B' ≔ match u, b [ ○. x, t. ↦ t. ]"

A window discriminee can also be matched against a variable pattern, which
let-binds that variable modally to it.  This doesn't match against anything,
so it doesn't require any transparency of the window:

  $ narya -v preserve.ny -e "def wvar (u : ○ ℕ) : ○ ℕ ≔ match u [ ○. w ↦ match (w :○| _) [ y ↦ ○. y ] ]" -e "def B' : CodType ≔ data [ t. | f. ]" -e "def wlater (u : ○ ℕ) (b : B') : ○ ℕ ≔ match u [ ○. w ↦ match b, (w :○| _) [ t., y ↦ ? | f., _ ↦ u ] ]" 2>&1 | tail -13
   ￫ info[I3003]
   ￮ hole ?0:
     
     b ≔ t. : B'
     w :○| ℕ
     u ≔ ○. w : ○ ℕ
     y ≔ w :○| ℕ
     ----------------------------------------------------------------------
     ○ ℕ
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  

The variable so bound can then be refuted, explicitly or automatically:

  $ narya preserve.ny -e "def B' : CodType ≔ data [ t. | f. ]" -e "def wref (u : ○ ⊥) (b : B') : ⊥' ≔ match u [ ○. w ↦ match b, (w :○| _) [ t., y ↦ . | f., y ↦ match (y :○| _) [ ] ] ]" -e "def wauto (u : ○ ⊥) (b : B') : ⊥' ≔ match u [ ○. w ↦ match b, (w :○| _) [ t., y ↦ match (y :○| _) [ ] ] ]"

A later discriminee with a window that is not a variable, such as one with an
explicit type, is let-bound modally once outside the whole match, and the
matches against it use the same window:

  $ narya preserve.ny -e "def B' : CodType ≔ data [ t. | f. ]" -e "def B : DomType ≔ data [ t. | f. ]" -e "def wtyped (u : ○ ⊥) (b : B') : ⊥' ≔ match u [ ○. w ↦ match b, (w :○| ⊥) [ t., y ↦ . | f., y ↦ match (y :○| _) [ ] ] ]" -e "def wtyped2 (u : ○ B) (b : B') : B' ≔ match u [ ○. w ↦ match b, (w :○| B) [ t., t. ↦ t. | t., f. ↦ f. | f., _ ↦ f. ] ]"

This is the same as a modal let-binding, whose type can be a placeholder to
indicate that the bound term should synthesize:

  $ narya preserve.ny -e "def wlet (u : ○ ℕ) : ○ ℕ ≔ match u [ ○. w ↦ let y :○| _ ≔ w in ○. y ]" -e "def nlet (n : ℕ) : ℕ ≔ let m : _ ≔ n in m"

Since ○ is transparent but not pellucid, it cannot be used as a window for
recursive datatypes, even ones with a single constructor, or datatypes that
mention their mutual companions:

  $ narya preserve.ny -e "def nbad (u : ○ ℕ) : ○ ℕ ≔ match u [ ○. w ↦ match (w :○| _) [ zero. ↦ u | suc. n ↦ u ] ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def nbad (u : ○ ℕ) : ○ ℕ ≔ match u [ ○. w ↦ match (w :○| _) [ zero. ↦ u | suc. n ↦ u ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype with recursive constructors requires at least 'finitary'
  
  [1]

  $ narya preserve.ny -e "def rbad (u : ○ R) : ⊥' ≔ match u [ ○. w ↦ match (w :○| _) [ r. y ↦ rbad (○. y) ] ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def rbad (u : ○ R) : ⊥' ≔ match u [ ○. w ↦ match (w :○| _) [ r. y ↦ rbad (○. y) ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype with recursive constructors requires at least 'finitary'
  
  [1]

  $ narya preserve.ny -e "def xbad (u : ○ X) : ○ Y ≔ match u [ ○. w ↦ match (w :○| _) [ x. v ↦ ○. v ] ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def xbad (u : ○ X) : ○ Y ≔ match u [ ○. w ↦ match (w :○| _) [ x. v ↦ ○. v ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

Recursion is detected in datatypes defined by let rec, but a non-recursive
let rec datatype is still non-recursive:

  $ narya preserve.ny -e "def LT : DomType ≔ let rec T : DomType ≔ data [ t. (_ : T) ] in T" -e "def lbad (u : ○ LT) : ○ LT ≔ match u [ ○. w ↦ match (w :○| _) [ t. y ↦ ○. y ] ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def lbad (u : ○ LT) : ○ LT ≔ match u [ ○. w ↦ match (w :○| _) [ t. y ↦ ○. y ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

  $ narya -v preserve.ny -e "def LN : DomType ≔ let rec T : DomType ≔ data [ n. ] in T" -e "def lgood (u : ○ LN) : ○ LN ≔ match u [ ○. w ↦ match (w :○| _) [ n. ↦ ○. (n.) ] ]" 2>&1 | tail -4
  
   ￫ info[I0000]
   ￮ constant lgood defined
  

Recursion hiding in the value of a let-bound variable is also detected, while
a clean let-bound variable is fine:

  $ narya preserve.ny -e "def DD : DomType ≔ let Z ≔ ((DD → DD) : DomType) in data [ d. (_ : Z) ]" -e "def dbad (u : ○ DD) : ○ DD ≔ match u [ ○. w ↦ match (w :○| _) [ d. y ↦ u ] ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def dbad (u : ○ DD) : ○ DD ≔ match u [ ○. w ↦ match (w :○| _) [ d. y ↦ u ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

  $ narya -v preserve.ny -e "def DN : DomType ≔ let Z ≔ (ℕ : DomType) in data [ d. (_ : Z) ]" -e "def dgood (u : ○ DN) : ○ DN ≔ match u [ ○. w ↦ match (w :○| _) [ d. y ↦ u ] ]" 2>&1 | tail -4
  
   ￫ info[I0000]
   ￮ constant dgood defined
  

The same goes for the variables of a let-only, which are free in its body but remember whether their bound terms are dirty:

  $ narya preserve.ny -e "def DO : DomType ≔ let only Z : DomType ≔ (DO → DO) in (data [ d. (_ : Z) ] : DomType)" -e "def dbad (u : ○ DO) : ○ DO ≔ match u [ ○. w ↦ match (w :○| _) [ d. y ↦ u ] ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def dbad (u : ○ DO) : ○ DO ≔ match u [ ○. w ↦ match (w :○| _) [ d. y ↦ u ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

  $ narya -v preserve.ny -e "def DO : DomType ≔ let only Z : DomType ≔ (DO → DO) and Y : DomType ≔ ℕ in (data [ d. (_ : Y) ] : DomType)" -e "def dgood (u : ○ DO) : ○ DO ≔ match u [ ○. w ↦ match (w :○| _) [ d. y ↦ u ] ]" 2>&1 | tail -4
  
   ￫ info[I0000]
   ￮ constant dgood defined
  

A datatype with an unsolved hole in a constructor type might turn out to be
recursive, so it conservatively rejects non-pellucid windows; solving the hole
with something non-recursive lifts the restriction, while solving it
recursively makes it permanent:

  $ narya preserve.ny -fake-interact "def H : DomType ≔ data [ h. (_ : ?) ] def hbad (u : ○ H) : ○ H ≔ match u [ ○. w ↦ match (w :○| _) [ h. y ↦ ○. (h. y) ] ]"
   ￫ info[I0000]
   ￮ constant H defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     DomType
  
   ￫ error[E1715]
   ￭ command line fake-interact
   1 | def H : DomType ≔ data [ h. (_ : ?) ] def hbad (u : ○ H) : ○ H ≔ match u [ ○. w ↦ match (w :○| _) [ h. y ↦ ○. (h. y) ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype that might have recursive constructors requires at least 'any'
  

  $ narya preserve.ny -fake-interact "def H : DomType ≔ data [ h. (_ : ?) ] solve 0 ≔ ⊥ def hgood (u : ○ H) : ○ H ≔ match u [ ○. w ↦ match (w :○| _) [ h. y ↦ ○. (h. y) ] ]"
   ￫ info[I0000]
   ￮ constant H defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     DomType
  
   ￫ info[I0005]
   ￮ hole solved
  
   ￫ info[I0000]
   ￮ constant hgood defined
  

  $ narya preserve.ny -fake-interact "def H : DomType ≔ data [ h. (_ : ?) ] solve 0 ≔ H def hbad (u : ○ H) : ○ H ≔ match u [ ○. w ↦ match (w :○| _) [ h. y ↦ ○. (h. y) ] ]"
   ￫ info[I0000]
   ￮ constant H defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     DomType
  
   ￫ info[I0005]
   ￮ hole solved
  
   ￫ error[E1715]
   ￭ command line fake-interact
   1 | def H : DomType ≔ data [ h. (_ : ?) ] solve 0 ≔ H def hbad (u : ○ H) : ○ H ≔ match u [ ○. w ↦ match (w :○| _) [ h. y ↦ ○. (h. y) ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype with indirectly recursive constructors requires at least 'any'
  

A datatype defined inside a hole solution that mentions its enclosing constant
is recursive:

  $ narya preserve.ny -fake-interact "def K : DomType ≔ ? solve 0 ≔ data [ k. (_ : K) ] def kbad (u : ○ K) : ○ K ≔ match u [ ○. w ↦ match (w :○| _) [ k. y ↦ ○. (k. y) ] ]"
   ￫ info[I0000]
   ￮ constant K defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     DomType
  
   ￫ info[I0005]
   ￮ hole solved
  
   ￫ error[E1715]
   ￭ command line fake-interact
   1 | def K : DomType ≔ ? solve 0 ≔ data [ k. (_ : K) ] def kbad (u : ○ K) : ○ K ≔ match u [ ○. w ↦ match (w :○| _) [ k. y ↦ ○. (k. y) ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype with recursive constructors requires at least 'finitary'
  

  $ narya preserve.ny -fake-interact "def L : DomType ≔ ? solve 0 ≔ data [ l. ] def lgood (u : ○ L) : ○ L ≔ match u [ ○. w ↦ match (w :○| _) [ l. ↦ ○. (l.) ] ]"
   ￫ info[I0000]
   ￮ constant L defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     DomType
  
   ￫ info[I0005]
   ￮ hole solved
  
   ￫ info[I0000]
   ￮ constant lgood defined
  

A mode theory gives each of its generating modalities a transparency, saying what can be
matched against inside a window annotated with it; a "transparent" clause overrides that.
The ordinary functor mode theory makes ○ 'singleton', so it can only be a window for a
match against a single-constructor non-recursive datatype -- not against ℕ.

  $ narya -e 'option modal ≔ functor def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def ℕ : DomType ≔ data [ zero. | suc. (_ : ℕ) ] def f (u : ○ ℕ) : ○ ℕ ≔ match u [ circle. w ↦ match (w :○| _) [ zero. ↦ circle. (zero.) | suc. n ↦ circle. n ] ]'
   ￫ error[E1715]
   ￭ command-line exec string
   1 | option modal ≔ functor def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def ℕ : DomType ≔ data [ zero. | suc. (_ : ℕ) ] def f (u : ○ ℕ) : ○ ℕ ≔ match u [ circle. w ↦ match (w :○| _) [ zero. ↦ circle. (zero.) | suc. n ↦ circle. n ] ]
     ^ window modality ○ has transparency 'singleton', but a datatype with recursive constructors requires at least 'finitary'
  
  [1]

Declaring ○ 'nonrecursive' is still not enough for a recursive datatype; 'any' is.

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ nonrecursive) def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def ℕ : DomType ≔ data [ zero. | suc. (_ : ℕ) ] def f (u : ○ ℕ) : ○ ℕ ≔ match u [ circle. w ↦ match (w :○| _) [ zero. ↦ circle. (zero.) | suc. n ↦ circle. n ] ]'
   ￫ error[E1715]
   ￭ command-line exec string
   1 | option modal ≔ functor (transparent ○ ≔ nonrecursive) def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def ℕ : DomType ≔ data [ zero. | suc. (_ : ℕ) ] def f (u : ○ ℕ) : ○ ℕ ≔ match u [ circle. w ↦ match (w :○| _) [ zero. ↦ circle. (zero.) | suc. n ↦ circle. n ] ]
     ^ window modality ○ has transparency 'nonrecursive', but a datatype with recursive constructors requires at least 'finitary'
  
  [1]

  $ narya -v -e 'option modal ≔ functor (transparent ○ ≔ any) def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def ℕ : DomType ≔ data [ zero. | suc. (_ : ℕ) ] def f (u : ○ ℕ) : ○ ℕ ≔ match u [ circle. w ↦ match (w :○| _) [ zero. ↦ circle. (zero.) | suc. n ↦ circle. n ] ]'
   ￫ info[I0100]
   ￮ options set: modal ≔ functor (transparent ○ ≔ any)
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant f defined
  

Between 'nonrecursive' and 'any' is 'finitary', which allows a datatype whose recursive
occurrences are all *direct*, meaning that the whole argument type of a constructor is an
instance of the family being defined.  ℕ is finitary; a W-type, whose constructor takes a
whole B-indexed family of predecessors, is not.

  $ narya -v -e 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def ℕ : DomType ≔ data [ zero. | suc. (_ : ℕ) ] def f (u : ○ ℕ) : ○ ℕ ≔ match u [ circle. w ↦ match (w :○| _) [ zero. ↦ circle. (zero.) | suc. n ↦ circle. n ] ]'
   ￫ info[I0100]
   ￮ options set: modal ≔ functor (transparent ○ ≔ finitary)
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant f defined
  

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def B : DomType ≔ data [ b0. | b1. ] def W : DomType ≔ data [ sup. (f : B → W) ] def g (u : ○ W) : ○ W ≔ match u [ circle. w ↦ match (w :○| _) [ sup. f ↦ circle. (sup. f) ] ]'
   ￫ error[E1715]
   ￭ command-line exec string
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def B : DomType ≔ data [ b0. | b1. ] def W : DomType ≔ data [ sup. (f : B → W) ] def g (u : ○ W) : ○ W ≔ match u [ circle. w ↦ match (w :○| _) [ sup. f ↦ circle. (sup. f) ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

Arguments that share a single type are classified together.

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def T : DomType ≔ data [ leaf. | node. (x y : T) ] def f (u : ○ T) : ○ T ≔ match u [ ○. w ↦ match (w :○| _) [ leaf. ↦ u | node. x y ↦ u ] ]'

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def T : DomType ≔ data [ leaf. | node. (x y : T → T) ] def f (u : ○ T) : ○ T ≔ match u [ ○. w ↦ match (w :○| _) [ leaf. ↦ u | node. x y ↦ u ] ]'
   ￫ error[E1715]
   ￭ command-line exec string
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def T : DomType ≔ data [ leaf. | node. (x y : T → T) ] def f (u : ○ T) : ○ T ≔ match u [ ○. w ↦ match (w :○| _) [ leaf. ↦ u | node. x y ↦ u ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

An occurrence anywhere but as the whole argument type is indirect, including one in an index
of a type that is itself an instance of the family.

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def B : DomType ≔ data [ b0. | b1. ] def W : DomType ≔ data [ wsup. (_ : V (B → W)) ] and V (A : DomType) : DomType ≔ data [ vnil. | vcons. (_ : A) (_ : V A) ] def m (u : ○ W) : ○ W ≔ match u [ circle. w ↦ match (w :○| _) [ wsup. v ↦ circle. (wsup. v) ] ]'
   ￫ error[E1715]
   ￭ command-line exec string
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ circle. (_ :○| A) ] def B : DomType ≔ data [ b0. | b1. ] def W : DomType ≔ data [ wsup. (_ : V (B → W)) ] and V (A : DomType) : DomType ≔ data [ vnil. | vcons. (_ : A) (_ : V A) ] def m (u : ○ W) : ○ W ≔ match u [ circle. w ↦ match (w :○| _) [ wsup. v ↦ circle. (wsup. v) ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

A datatype with a direct occurrence and an unsolved hole is at least finitary, and
might be worse.  Solving the hole without occurrences makes it finitary, while an
occurrence in the solution of a hole is always counted as indirect.

  $ narya -fake-interact 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D : DomType ≔ data [ z. | s. (_ : D) | h. (_ : ?) ] def f (u : ○ D) : ○ D ≔ match u [ ○. w ↦ match (w :○| _) [ z. ↦ u | s. _ ↦ u | h. _ ↦ u ] ]' 2>&1 | tail -4
   ￭ command line fake-interact
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D : DomType ≔ data [ z. | s. (_ : D) | h. (_ : ?) ] def f (u : ○ D) : ○ D ≔ match u [ ○. w ↦ match (w :○| _) [ z. ↦ u | s. _ ↦ u | h. _ ↦ u ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with recursive constructors that might be indirectly recursive requires at least 'any'
  

  $ narya -v -fake-interact 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D : DomType ≔ data [ z. | s. (_ : D) | h. (_ : ?) ] solve 0 ≔ ⊥ def f (u : ○ D) : ○ D ≔ match u [ ○. w ↦ match (w :○| _) [ z. ↦ u | s. _ ↦ u | h. _ ↦ u ] ]' 2>&1 | tail -3
   ￫ info[I0000]
   ￮ constant f defined
  

  $ narya -fake-interact 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D : DomType ≔ data [ z. | s. (_ : D) | h. (_ : ?) ] solve 0 ≔ D → D def f (u : ○ D) : ○ D ≔ match u [ ○. w ↦ match (w :○| _) [ z. ↦ u | s. _ ↦ u | h. _ ↦ u ] ]' 2>&1 | tail -4
   ￭ command line fake-interact
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D : DomType ≔ data [ z. | s. (_ : D) | h. (_ : ?) ] solve 0 ≔ D → D def f (u : ○ D) : ○ D ≔ match u [ ○. w ↦ match (w :○| _) [ z. ↦ u | s. _ ↦ u | h. _ ↦ u ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'
  

The same goes for a hole in an index of an instance of the family.

  $ narya -fake-interact 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D (A : DomType) : DomType ≔ data [ c. (_ : D ?) ] def f (A :○| DomType) (u : ○ (D A)) : ○ (D A) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | tail -4
   ￭ command line fake-interact
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D (A : DomType) : DomType ≔ data [ c. (_ : D ?) ] def f (A :○| DomType) (u : ○ (D A)) : ○ (D A) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with recursive constructors that might be indirectly recursive requires at least 'any'
  

  $ narya -v -fake-interact 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D (A : DomType) : DomType ≔ data [ c. (_ : D ?) ] solve 0 ≔ A def f (A :○| DomType) (u : ○ (D A)) : ○ (D A) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | tail -3
   ￫ info[I0000]
   ￮ constant f defined
  

  $ narya -fake-interact 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D (A : DomType) : DomType ≔ data [ c. (_ : D ?) ] solve 0 ≔ D A def f (A :○| DomType) (u : ○ (D A)) : ○ (D A) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | tail -4
   ￭ command line fake-interact
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D (A : DomType) : DomType ≔ data [ c. (_ : D ?) ] solve 0 ≔ D A def f (A :○| DomType) (u : ○ (D A)) : ○ (D A) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'
  

A let-bound instance of the family is direct, but not if there is another occurrence
in its indices.

  $ narya -v -e 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D (A : DomType) : DomType ≔ let Z ≔ D A in data [ c. (_ : Z) ] def f (A :○| DomType) (u : ○ (D A)) : ○ (D A) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | tail -3
   ￫ info[I0000]
   ￮ constant f defined
  

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D (A : DomType) : DomType ≔ let Z ≔ D (D A) in data [ c. (_ : Z) ] def f (A :○| DomType) (u : ○ (D A)) : ○ (D A) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]'
   ￫ error[E1715]
   ￭ command-line exec string
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def ⊥ : DomType ≔ data [ ] def D (A : DomType) : DomType ≔ let Z ≔ D (D A) in data [ c. (_ : Z) ] def f (A :○| DomType) (u : ○ (D A)) : ○ (D A) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

The modality is named as the user writes it, so a renaming applies to the clause too.

  $ narya -v -e 'option modal ≔ functor (modalities ≔ c, transparent c ≔ any) axiom A : DomType'
   ￫ info[I0100]
   ￮ options set: modal ≔ functor (modalities ≔ c, transparent c ≔ any)
  
   ￫ info[I0001]
   ￮ axiom A assumed
  

  $ narya -e 'option modal ≔ functor (modalities ≔ c, transparent ○ ≔ any) axiom A : DomType'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ functor (modalities ≔ c, transparent ○ ≔ any) axiom A : DomType
     ^ invalid type theory options:
       no generating modality named '○', so it has no transparency
  
  [1]

There can be one clause for each generating modality, but only one.

  $ narya -e 'option modal ≔ adjunction (transparent △ ≔ any, transparent □ ≔ none) axiom A : Type'

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ any, transparent ○ ≔ none) axiom A : DomType'
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option modal ≔ functor (transparent ○ ≔ any, transparent ○ ≔ none) axiom A : DomType
     ^ invalid 'option modal': duplicate transparency for modality '○'
  
  [1]

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ opaque) axiom A : DomType'
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option modal ≔ functor (transparent ○ ≔ opaque) axiom A : DomType
     ^ invalid 'option modal': unknown transparency 'opaque'
  
  [1]


The "about" command displays window modalities

  $ narya compose.ny -e "about lax"
  X u ↦ match u [ ▱. y ↦ match (y :▱| _) [ ○. x ↦ ▱○. x ] ]
    : (X :▱○| AType) (u : ▱ (○ X)) → ▱○ X
  

An occurrence of a different constant in the same mutual block is indirect, since that constant could be defined to be anything, such as a function-type:

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def F : DomType ≔ D → D and D : DomType ≔ data [ c. (_ : F) ] def f (u : ○ D) : ○ D ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]'
   ￫ error[E1715]
   ￭ command-line exec string
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def F : DomType ≔ D → D and D : DomType ≔ data [ c. (_ : F) ] def f (u : ○ D) : ○ D ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

This is conservative: it also applies to datatypes that are in fact mutually finitary.

  $ narya -e 'option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def Even : DomType ≔ data [ zero. | suc. (_ : Odd) ] and Odd : DomType ≔ data [ suc. (_ : Even) ] def f (u : ○ Even) : ○ Even ≔ match u [ ○. w ↦ match (w :○| _) [ zero. ↦ u | suc. _ ↦ u ] ]'
   ￫ error[E1715]
   ￭ command-line exec string
   1 | option modal ≔ functor (transparent ○ ≔ finitary) def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ] def Even : DomType ≔ data [ zero. | suc. (_ : Odd) ] and Odd : DomType ≔ data [ suc. (_ : Even) ] def f (u : ○ Even) : ○ Even ≔ match u [ ○. w ↦ match (w :○| _) [ zero. ↦ u | suc. _ ↦ u ] ]
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'
  
  [1]

We test some other ways that a recursive occurrence could be hidden.  In the following tests we display only the error message; there is none if the match is accepted.

If a datatype is only part of the definition of a constant, an instance of that constant could be a different part of it, so it is indirect:

  $ narya recursion.ny -fake-interact 'def D (b : B) : DomType ≔ match b [ t. ↦ data [ c. (_ : D f.) ] | f. ↦ D t. → D t. ] def g (u : ○ (D t.)) : ○ (D t.) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

  $ narya recursion.ny -fake-interact 'def P : DomType ≔ sig ( a : DomType, b : DomType ) def D : P ≔ (a ≔ data [ c. (_ : D .b) ], b ≔ D .a → D .a) def g (u : ○ (D .a)) : ○ (D .a) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

  $ narya recursion.ny -fake-interact 'def D (b : B) : DomType ≔ match b [ t. ↦ data [ c. (_ : D f.) ] | f. ↦ ? ] solve 0 ≔ D t. → D t. def g (u : ○ (D t.)) : ○ (D t.) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

This is conservative, applying also to families defined by structural recursion:

  $ narya recursion.ny -fake-interact 'def Fin (n : ℕ) : DomType ≔ match n [ zero. ↦ data [ ] | suc. n ↦ data [ zero. | suc. (_ : Fin n) ] ] def g (u : ○ (Fin 1)) : ○ (Fin 1) ≔ match u [ ○. w ↦ match (w :○| _) [ zero. ↦ u | suc. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

But parameters, indices, and let-bindings are fine:

  $ narya recursion.ny -fake-interact 'def V (A : DomType) : ℕ → DomType ≔ let W : ℕ → DomType ≔ V A in data [ nil. : V A 0 | cons. : (n : ℕ) (_ : A) (_ : W n) → V A (suc. n) ] def g (u : ○ (V B 0)) : ○ (V B 0) ≔ match u [ ○. w ↦ match (w :○| _) [ nil. ↦ u | cons. n x xs ↦ u ] ]' 2>&1 | grep transparency
  [1]

Occurrences in the output type of a constructor are indirect, except for its head:

  $ narya recursion.ny -fake-interact 'def D : DomType → DomType ≔ data [ c. : D (D ⊥ → D ⊥) ] def g (u : ○ (D (D ⊥ → D ⊥))) : ○ (D (D ⊥ → D ⊥)) ≔ match u [ ○. w ↦ match (w :○| _) [ c. ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

  $ narya recursion.ny -fake-interact 'def D : DomType → DomType ≔ data [ c. : D ? ] solve 0 ≔ D ⊥ → D ⊥ def g (u : ○ (D (D ⊥ → D ⊥))) : ○ (D (D ⊥ → D ⊥)) ≔ match u [ ○. w ↦ match (w :○| _) [ c. ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

A let-bound variable remembers the occurrences in its value when a match refines the context, and in the context of a hole:

  $ narya recursion.ny -fake-interact 'def D (b : B) : DomType ≔ let Z : DomType ≔ D b → D b in match b [ t. ↦ data [ c. (_ : Z) ] | f. ↦ ⊥ ] def g (u : ○ (D t.)) : ○ (D t.) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

  $ narya recursion.ny -fake-interact 'def D (b : B) : DomType ≔ let rec Z : DomType ≔ D b → D b in match b [ t. ↦ data [ c. (_ : Z) ] | f. ↦ ⊥ ] def g (u : ○ (D t.)) : ○ (D t.) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

  $ narya recursion.ny -fake-interact 'def D : DomType ≔ let Z : DomType ≔ D → D in ? solve 0 ≔ data [ c. (_ : Z) ] def g (u : ○ (D)) : ○ (D) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

  $ narya recursion.ny -fake-interact 'def D : DomType ≔ let Z : DomType ≔ D → D in data [ c. (_ : ?) ] solve 0 ≔ Z def g (u : ○ (D)) : ○ (D) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

A variable that a match binds to the value of an index might contain occurrences, and so might any other variable whose value refers to it:

  $ narya recursion.ny -fake-interact 'def F : DomType ≔ D F rfl. → ⊥ and D (X : DomType) (p : EqT F X) : DomType ≔ match p [ rfl. ↦ data [ c. (_ : X) ] ] def g (u : ○ (D F rfl.)) : ○ (D F rfl.) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

  $ narya recursion.ny -fake-interact 'def F : DomType ≔ D F rfl. → ⊥ and D (X : DomType) (p : EqT F X) : DomType ≔ let Z : DomType ≔ X in match p [ rfl. ↦ data [ c. (_ : Z) ] ] def g (u : ○ (D F rfl.)) : ○ (D F rfl.) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ ↦ u ] ]' 2>&1 | grep transparency
     ^ window modality ○ has transparency 'finitary', but a datatype with indirectly recursive constructors requires at least 'any'

But not if the index consists only of constructors and variables.  We test this with a transparency that would forbid any recursion:

  $ sed -e 's/finitary/nonrecursive/' recursion.ny >nonrecursive.ny
  $ narya nonrecursive.ny -e 'def V : ℕ → DomType ≔ data [ v. : (n : ℕ) → V (suc. n) ] def D (n : ℕ) (v : V n) : DomType ≔ let Z : DomType ≔ ⊤ in match v [ v. m ↦ data [ c. (_ : Eq ℕ n n) (_ : Z) ] ] def g (u : ○ (D 1 (v. 0))) : ○ (D 1 (v. 0)) ≔ match u [ ○. w ↦ match (w :○| _) [ c. _ _ ↦ u ] ]'

A let-bound variable also remembers its occurrences in the degenerated context of a higher comatch:

  $ narya highercomatch.ny -e 'def F : Type ≔ ⊤ def s : S ≔ let Z : Type ≔ F in [ .a.p ↦ data [ c. (_ : Z.0) ] ] def f (u :♭| s⁽ᵖ⁾ .a.1) : ⊤ ≔ match (u :♭| _) [ c. _ ↦ star. ]'
  $ narya highercomatch.ny -e 'def F : Type ≔ s⁽ᵖ⁾ .a.1 → ⊥ and s : S ≔ let Z : Type ≔ F in [ .a.p ↦ data [ c. (_ : Z.0) ] ] def f (u :♭| s⁽ᵖ⁾ .a.1) : ⊤ ≔ match (u :♭| _) [ c. _ ↦ star. ]' 2>&1 | grep transparency
     ^ window modality ♭ has transparency 'nonrecursive', but a datatype with indirectly recursive constructors requires at least 'any'
