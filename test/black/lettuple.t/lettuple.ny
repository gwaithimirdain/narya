def bool : Type ≔ data [ true. | false. ]

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

def triple (A B C : Type) : Type ≔ sig ( one : A, two : B, three : C )

{` The variables are let-bound to the projections. `}
def swap (A B : Type) (u : prod A B) : prod B A ≔ let (a, b) ≔ u in (b, a)

def swap_eq (A B : Type) (u : prod A B)
  : Id (prod B A) (swap A B u) (u .snd, u .fst)
  ≔ refl (swap A B u)

{` A dependent pair, where the type of the second component mentions the first. `}
def snd (A : Type) (B : A → Type) (u : Σ A B) : B (u .fst) ≔
  let (a, b) ≔ u in
  b

{` The bound term is typechecked once, and needn't be a variable. `}
def swap' (A B : Type) (f : A → prod A B) (x : A) : prod B A ≔
  let (a, b) ≔ f x in
  (b, a)

{` A let-binding of a tuple pattern synthesizes if its body does. `}
def swap'' (A B : Type) (u : prod A B)
  ≔ let (a, b) ≔ u in (b, a) : prod B A

{` The type can be given explicitly. `}
def first (A B : Type) (u : prod A B) : A ≔ let (a, _) : prod A B ≔ u in a

{` Nested, labeled, and blank components. `}
def assoc (A B C : Type) (u : prod (prod A B) C) : prod A (prod B C) ≔
  let ((a, b), c) ≔ u in
  (a, (b, c))

def rearrange (A B C : Type) (u : triple A B C) : triple C B A ≔
  let (three ≔ c, a, b) ≔ u in
  (c, b, a)

def third (A B C : Type) (u : triple A B C) : C ≔ let (_, _, c) ≔ u in c

def wrap (A : Type) : Type ≔ sig ( it : A )

def unwrap (A : Type) (u : wrap A) : A ≔ let (_ ≔ a) ≔ u in a

{` It can be part of a case tree. `}
def conj (u : prod bool bool) : bool ≔
  let (a, b) ≔ u in
  match a [ true. ↦ b | false. ↦ false. ]

{` And it works at higher dimensions. `}
def fst2 (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1)
  : Id A (u0 .fst) (u1 .fst)
  ≔
  let (a2, _) ≔ u2 in
  a2

{` A labeled component gets its field wherever it appears, and the unlabeled ones get the remaining fields in order. `}
def unordered (A B C : Type) (u : triple A B C) : triple C B A ≔
  let (a, three ≔ c, b) ≔ u in
  (c, b, a)

def unordered_eq (A B C : Type) (u : triple A B C)
  : Id (triple C B A) (unordered A B C u) (u .three, u .two, u .one)
  ≔ refl (unordered A B C u)
