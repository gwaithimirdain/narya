def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]
def List (A : Type) : Type ≔ data [ nil. | cons. (_ : A) (_ : List A) ]
def Bool : Type ≔ data [ true. | false. ]

` Strictly positive datatypes, directly or under function-types
def Tree : Type ≔ data [ leaf. | node. (_ : Tree) (_ : Tree) ]
def W (A : Type) (B : A → Type) : Type ≔ data [ sup. (a : A) (f : B a → W A B) ]
def Ord : Type ≔ data [ zero. | suc. (_ : Ord) | lim. (_ : ℕ → Ord) ]

` Mutual definitions
def Even : Type ≔ data [ zero. | suc. (_ : Odd) ]
and Odd : Type ≔ data [ suc. (_ : Even) ]

` A family defined by cases, whose branches refer to each other
def T (b : Bool) : Type ≔ match b [
| false. ↦ data [ c. ]
| true. ↦ data [ d. (_ : T false. → ℕ) ] ]

` Induction-recursion, where the recursive function doesn't mention the datatype
def U : Type ≔ data [ nat. | pi. (A : U) (B : El A → U) ]
and El (X : U) : Type ≔ match X [ nat. ↦ ℕ | pi. A B ↦ (x : El A) → El (B x) ]
