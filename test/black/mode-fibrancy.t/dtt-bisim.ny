option dtt

def idT (A : Type) : Type.isBisim A A (x y ↦ Id A x y) ≔ [
| .trr ↦ a ↦ a
| .liftr ↦ a ↦ refl a
| .trl ↦ b ↦ b
| .liftl ↦ b ↦ refl b
| .ide.e ↦ a0 b0 r0 a1 b1 r1 ↦ ? ]

def idD (A : Disc) : Disc.isBisim A A (x y ↦ Id A x y) ≔ [
| .trr ↦ a ↦ a
| .liftr ↦ a ↦ refl a
| .trl ↦ b ↦ b
| .liftl ↦ b ↦ refl b
| .ide.e ↦ a0 b0 r0 a1 b1 r1 ↦ ?
| .idd.d ↦ a0 b0 r0 ↦ ? ]
