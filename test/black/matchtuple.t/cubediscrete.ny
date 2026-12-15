option parametric p (rel, Br) ≔ 2
and modal ≔ spatial (discrete ≔ p)

def bool : Type ≔ data [ true. | false. ]

{` The ♭-modal field a disappears at positive dimensions, since ♭ is nonparametric, but not at the vertices. `}
def M : Type ≔ sig ( (x :♭| _) .a : bool, y .b : bool )

{` So a higher-dimensional split must include it, and the cube of new variables for it has no top face: here there are only p.0 and p.1. `}
def idM (u0 u1 : M) (u2 : Br M u0 u1) : Br M u0 u1 ≔ match u2 [
| (p, q) ⤇ (b ≔ q.2)]

def idM_eta (u0 u1 : M) (u2 : Br M u0 u1)
  : Br (Br M u0 u1) (idM u0 u1 u2) u2
  ≔ rel u2

{` Further matches can refine the context containing the missing face. `}
def nested (u0 u1 : M) (u2 : Br M u0 u1) : Br M u0 u1 ≔ match u2 [
| (p, q) ⤇ match q.2 [ true. ⤇ (b ≔ true.⁽ᵖ⁾) | false. ⤇ (b ≔ false.⁽ᵖ⁾) ]]

def nested_eta (u0 u1 : M) (u2 : Br M u0 u1)
  : Br (Br M u0 u1) (nested u0 u1 u2) u2
  ≔ match u2 [
| (p, q) ⤇ match q.2 [
  | true. ⤇ rel (b ≔ true.⁽ᵖ⁾)
  | false. ⤇ rel (b ≔ false.⁽ᵖ⁾)]]

{` A zero-dimensional split, evaluated in a degenerated environment. `}
def second (u : M) : bool ≔ match u [ (p, q) ↦ q ]

axiom w0 : M

axiom w1 : M

axiom w2 : Br M w0 w1

def second_refl : Br (Br bool (w0 .b) (w1 .b)) (rel second w2) (w2 .b)
  ≔ rel (w2 .b)

def idM_refl : Br (Br (Br M w0 w1) w2 w2) (rel (idM w0 w1 w2)) (rel w2)
  ≔ rel (rel w2)
