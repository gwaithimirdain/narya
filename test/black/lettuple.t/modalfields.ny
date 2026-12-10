option modal ≔ spatial

def N : Type ≔ data [ zero. | suc. (_ : N) ]

{` A record with a ♭-modal field, whose component in a tuple is behind a ♯-lock. `}
def M : Type ≔ sig ( (x :♭| _) .a : N, y .b : N )

def first (u : M) : M ≔ let (p, q) ≔ u in (p, q)

def first_eta (u : M) : Id M (first u) u ≔ refl u

def ♯ (A :♯| Type) : Type ≔ sig ( (_ :♭| _) .♯ : A )

{` Nested modal fields compose their modalities. `}
def join (A :♯| Type) (x : ♯ (♯ A)) : ♯ A ≔
  let (_ ≔ (_ ≔ y)) ≔ x in
  (_ ≔ y)

def join_tuple (A :♯| Type) (a :♯| A)
  : Id (♯ A) (join A (_ ≔ (_ ≔ a))) (_ ≔ a)
  ≔ refl (_ ≔ a)

{` At higher dimensions too. `}
def first2 (u0 u1 : M) (u2 : Id M u0 u1) : Id M u0 u1 ≔
  let (p2, q2) ≔ u2 in
  (p2, q2)

def first2_eta (u0 u1 : M) (u2 : Id M u0 u1)
  : Id (Id M u0 u1) (first2 u0 u1 u2) u2
  ≔ refl u2
