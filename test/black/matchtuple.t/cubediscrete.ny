def bool : Type ≔ data [ true. | false. ]

{` The ♭-modal field a disappears at positive dimensions, since ♭ is nonparametric, but not at the vertices. `}
def M : Type ≔ sig ( (x :♭| _) .a : bool, y .b : bool )

{` So a higher-dimensional split must include it, and the cube of new variables for it has no top face: here there are only p.0 and p.1. `}
def idM (u0 u1 : M) (u2 : Id M u0 u1) : Id M u0 u1 ≔ match u2 [
| (p, q) ⤇ (b ≔ q.2)]

def idM_eta (u0 u1 : M) (u2 : Id M u0 u1)
  : Id (Id M u0 u1) (idM u0 u1 u2) u2
  ≔ refl u2

{` Further matches can refine the context containing the missing face. `}
def nested (u0 u1 : M) (u2 : Id M u0 u1) : Id M u0 u1 ≔ match u2 [
| (p, q) ⤇ match q.2 [ true. ⤇ (b ≔ true.⁽ᵉ⁾) | false. ⤇ (b ≔ false.⁽ᵉ⁾) ]]

def nested_eta (u0 u1 : M) (u2 : Id M u0 u1)
  : Id (Id M u0 u1) (nested u0 u1 u2) u2
  ≔ match u2 [
| (p, q) ⤇ match q.2 [
  | true. ⤇ refl (b ≔ true.⁽ᵉ⁾)
  | false. ⤇ refl (b ≔ false.⁽ᵉ⁾)]]

{` A zero-dimensional split, evaluated in a degenerated environment. `}
def second (u : M) : bool ≔ match u [ (p, q) ↦ q ]

axiom w0 : M

axiom w1 : M

axiom w2 : Id M w0 w1

def second_refl : Id (Id bool (w0 .b) (w1 .b)) (refl second w2) (w2 .b)
  ≔ refl (w2 .b)

def idM_refl : Id (Id (Id M w0 w1) w2 w2) (refl (idM w0 w1 w2)) (refl w2)
  ≔ refl (refl w2)
