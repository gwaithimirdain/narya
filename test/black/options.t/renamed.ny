option modal ≔ spatial (modes ≔ U, modalities ≔ b s, transparent b ≔ any)

axiom A : U

def f (X :b| U) : U ≔ X

axiom S : (X :b| U) → ((x :b| X) → U) → U

notation(1) (x :b| X) "⊗" Y … ≔ S X (x ↦ Y)
