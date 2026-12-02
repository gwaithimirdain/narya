def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

axiom A : Type

axiom B : A → Type

axiom a0 : A

axiom a1 : A

axiom a2 : Id A a0 a1

axiom f : A → Σ A (x ↦ Σ (B x) (_ ↦ A))

def g (x : A) : Σ A B ≔ let (p, (q, _)) ≔ f x in (p, q)
