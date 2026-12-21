option parametric p (rel, Br) ≔ 2

axiom A : Type

def foo : Type ≔ codata [
| x .f : A
| x .f.p : A → A ]
