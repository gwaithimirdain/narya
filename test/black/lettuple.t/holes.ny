def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

{` The variables appear in the context of a hole with their values. `}
def hole (A B C : Type) (f : A → prod (prod A B) C) (x : A) : C ≔
  let ((a, _), c) ≔ f x in
  ?
