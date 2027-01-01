option modal ≔ ambiflector

axiom A : Type

{` A record type with a modal field satisfies η-conversion. `}
def R : Type ≔ sig ( (x :♮| _) .f : A )

def r_eq (x : R) : Id R x (x #ø) ≔ refl x

{` A codatatype has the same equalities between keyed elements. `}
def N : Type ≔ codata [ (x :♮| _) .f : A ]

def n_eq (x : N) : Id N x (x #ø) ≔ refl x

def app_eq (B : Type) (g : B → N) (b : B) : Id N (g b) (g b #ø)
  ≔ refl (g b)

{` This is respected by everything. `}
def arg_eq (B : Type) (g : N → B) (x : N) : Id B (g x) (g (x #ø))
  ≔ refl (g x)

def Pair : Type ≔ sig ( fst : N, snd : N )

def pair_eq (x y : N) : Id Pair (x, y) (x #ø, y) ≔ refl ((x, y) : Pair)

def proj_eq (x :♮| N) : Id A (x .f) (x #ø .f) ≔ refl (x .f)

{` It applies at higher dimensions. `}
def id_eq (x y : N) (p : Id N x y) : Id (Id N x y) p (p #ø) ≔ refl p

{` It only has to look at each modality once. `}
def Two : Type ≔ codata [ (x :♮| _) .f : A | (x :♮| _) .g : N ]

def two_eq (x : Two) : Id Two x (x #ø) ≔ refl x

{` It terminates for corecursive definitions, which are still generative. `}
def S : Type ≔ codata [ (x :♮| _) .head : A | (x :♮| _) .tail : S ]

def const (a :♮♮| A) : S ≔ [ .head ↦ a | .tail ↦ const a ]

def const' (a :♮♮| A) : S ≔ [ .head ↦ a | .tail ↦ const' a ]

def const_eq (a :♮♮| A) : Id S (const a) (const a #ø) ≔ refl (const a)

def const_ne (a :♮♮| A) : Id S (const a) (const' a) ≔ refl (const a)

{` Different variables aren't equal. `}
def n_ne (x y : N) : Id N x y ≔ refl x

{` If there is a nonmodal field, then a key can make a difference. `}
def Mixed : Type ≔ codata [ (x :♮| _) .f : A | x .g : A ]

def mixed_ne (x : Mixed) : Id Mixed x (x #ø) ≔ refl x

def mixed_proj_eq (x :♮| Mixed) : Id A (x .f) (x #ø .f) ≔ refl (x .f)

def mixed_proj_ne (x : Mixed) : Id A (x .g) (x #ø .g) ≔ refl (x .g)
