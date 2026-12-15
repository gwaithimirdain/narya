def bool : Type ≔ data [ true. | false. ]

def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]

def List (A : Type) : Type ≔ data [ nil. | cons. (x : A) (xs : List A) ]

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def triple (A B C : Type) : Type ≔ sig ( one : A, two : B, three : C )

{` Matching a variable against a tuple pattern splits it into its fields. `}
def swap (A B : Type) (u : prod A B) : prod B A ≔ match u [
| (a, b) ↦ (b, a)]

def swap_tuple (A B : Type) (a : A) (b : B)
  : Id (prod B A) (swap A B (a, b)) (b, a)
  ≔ refl (b, a)

{` The split always computes, since its variables are the projections. `}
def swap_eta (A B : Type) (u : prod A B)
  : Id (prod B A) (swap A B u) (u .snd, u .fst)
  ≔ refl (u .snd, u .fst)

{` Also in a degenerated environment. `}
def swap_refl (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  : Id (Id B (u0 .snd) (u1 .snd)) (refl (swap A B) u2 .fst) (u2 .snd)
  ≔ refl (u2 .snd)

{` Nested patterns are matched against the new variables, refining the types of the others. `}
def Σbool (P : bool → Type) (f : P true. → P false.) (u : Σ bool P)
  : P false.
  ≔ match u [ (true., p) ↦ f p | (false., p) ↦ p ]

{` Nested tuple patterns, labels, and blanks. `}
def assoc (A B C : Type) (u : prod (prod A B) C) : prod A (prod B C)
  ≔ match u [ ((a, b), c) ↦ (a, (b, c)) ]

def assoc_tuple (A B C : Type) (a : A) (b : B) (c : C)
  : Id (prod A (prod B C)) (assoc A B C ((a, b), c)) (a, (b, c))
  ≔ refl (a, (b, c))

def third (A B C : Type) (u : triple A B C) : C ≔ match u [
| (one ≔ _, two ≔ _, three ≔ c) ↦ c]

def fst (A B : Type) : prod A B → A ≔ [ (a, _) ↦ a ]

{` Tuple patterns inside constructor patterns, and multiple discriminees. `}
def firsts : List (prod ℕ ℕ) → List ℕ ≔ [
| nil. ↦ nil.
| cons. (zero., n) rest ↦ cons. n (firsts rest)
| cons. (suc. m, _) rest ↦ cons. m (firsts rest)]

def firsts_test
  : Id (List ℕ) (firsts (cons. (0, 5) (cons. (3, 7) nil.)))
      (cons. 5 (cons. 2 nil.))
  ≔ refl (cons. 5 (cons. 2 nil.))

def both (u : prod bool bool) (b : bool) : bool ≔ match u, b [
| (true., c), true. ↦ c
| (true., _), false. ↦ false.
| (false., _), _ ↦ false.]

{` A match against a term that isn't a variable doesn't refine anything: as for a datatype, its variables are free and unrelated to the discriminee. `}
def nonvar (A B : Type) (f : A → prod A B) (x : A) : B ≔ match f x [
| (_, b) ↦ b]

{` Nor does a match in synthesizing position, whose type mustn't depend on its variables. `}
def synthesizing (A B : Type) (u : prod A B) ≔ match u [
| (a, b) ↦ (b, a) : prod B A]

{` Deep patterns under a discriminee that isn't a variable. `}
def deepnonvar (g : bool → prod bool bool) (t : bool) : bool ≔ match g t [
| (true., b) ↦ b
| (false., _) ↦ false.]

def deepnonvar_test
  : Id bool (deepnonvar (_ ↦ (true., false.)) true.) false.
  ≔ refl false.

{` Since the variables are free, the nested matches can refine the types of the later ones. `}
def deepnonvar_dep (Q : bool → Type) (C : Type) (h : Q true. → C)
  (k : Q false. → C) (g : bool → Σ bool Q) (t : bool)
  : C
  ≔ match g t [ (true., q) ↦ h q | (false., q) ↦ k q ]

{` An explicitly non-dependent match doesn't emit a hint. `}
def nondep (A B : Type) (f : A → prod A B) (x : A) : B
  ≔ match f x return _ [ (_, b) ↦ b ]

{` To bind variables to the fields of a term, use a let-binding instead. `}
def nonvar_let (A B : Type) (P : prod A B → Type)
  (p : (a : A) (b : B) → P (a, b)) (f : A → prod A B) (x : A)
  : P (f x)
  ≔
  let (a, b) ≔ f x in
  p a b
