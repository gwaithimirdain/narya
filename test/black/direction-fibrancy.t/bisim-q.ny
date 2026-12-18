option parametric q ≔ 1

{` The corecursive field of bisimulations for the direction q is named idq.q. `}
def idB (A : Type) : isBisim A A (x y ↦ Id A x y) ≔ [
| .trr ↦ a ↦ a
| .liftr ↦ a ↦ refl a
| .trl ↦ b ↦ b
| .liftl ↦ b ↦ refl b
| .ide.e ↦ a0 b0 r0 a1 b1 r1 ↦ ? ]
