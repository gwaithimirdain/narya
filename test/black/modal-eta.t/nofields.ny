{` Any two elements of a codatatype with no fields are equal. `}
def One : Type ≔ codata [ ]

def one_eq (x y : One) : Id One x y ≔ refl x

def one_id_eq (x y : One) (p q : Id One x y) : Id (Id One x y) p q
  ≔ refl p

def fun_eq (A : Type) (f g : A → One) : Id (A → One) f g ≔ refl f

def arg_eq (A : Type) (f : One → A) (x y : One) : Id A (f x) (f y)
  ≔ refl (f x)

{` But not if there is a field. `}
def Some (A : Type) : Type ≔ codata [ x .f : A ]

def some_ne (A : Type) (x y : Some A) : Id (Some A) x y ≔ refl x
