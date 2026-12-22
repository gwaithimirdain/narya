option parametric p (rel, Br) ≔ 2

axiom A : Type

{` There are two ways of defining a double square root: directly with a 2-dimensional field, or by iterating ordinary square roots.  Here we prove that those are equivalent. `}

def √A : Type ≔ codata [ x .r.p : A ]

def √√A : Type ≔ codata [ x .rr.pp : A ]

def √_√A : Type ≔ codata [ x .r_r.p : √A ]

def f (x : √√A) : √_√A ≔ [ .r_r.p ↦ [ .r.p ↦ x.22 .rr.12 ] ]

def g (x : √_√A) : √√A ≔ [ .rr.pp ↦ x.22 .r_r.1 .r.1 ]

{` This depends on the characterization of the identity types of higher coinductive types as other higher coinductive types. `}

def fg (x : √_√A) : Br √_√A (f (g x)) x ≔ [
| .r_r.1 ↦ rel x .r_r.1
| .r_r.p ↦ [ .r.1 ↦ rel x.2 .r_r.1 .r.1 | .r.p ↦ rel (x.22 .r_r.1 .r.1) ]]

def gf (x : √√A) : Br √√A (g (f x)) x ≔ [
| .rr.1p ↦ rel x.2 .rr.12
| .rr.p1 ↦ rel x.2 .rr.21
| .rr.pp ↦ rel (x.22 .rr.12)]
