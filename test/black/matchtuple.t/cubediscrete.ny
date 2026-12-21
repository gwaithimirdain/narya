option parametric p (rel, Br) ≔ 2
and modal ≔ spatial (discrete ≔ p)

def bool : Type ≔ data [ true. | false. ]

{` The ♭-modal field a disappears at positive dimensions, since ♭ is nonparametric, but not at the vertices. `}
def M : Type ≔ sig ( (x :♭| _) .a : bool, y .b : bool )

{` So, as for a tuple, a higher-dimensional split must omit it or give it as a dot. `}
def idM (u0 u1 : M) (u2 : Br M u0 u1) : Br M u0 u1 ≔ match u2 [
| (b ≔ q) ↦ (b ≔ q)]

def idM_eta (u0 u1 : M) (u2 : Br M u0 u1)
  : Br (Br M u0 u1) (idM u0 u1 u2) u2
  ≔ rel u2

{` But the vertices, which have both fields, can be split too, and then further matches can refine. `}
def nested (u0 u1 : M) (u2 : Br M u0 u1) : Br M u0 u1 ≔ match u0, u1, u2 [
| (_, _), (_, _), (., q) ↦ match q [
  | true. ⤇ (b ≔ true.⁽ᵖ⁾)
  | false. ⤇ (b ≔ false.⁽ᵖ⁾)]]

def nested_eta (u0 u1 : M) (u2 : Br M u0 u1)
  : Br (Br M u0 u1) (nested u0 u1 u2) u2
  ≔ match u0, u1, u2 [
| (_, _), (_, _), (b ≔ q) ↦ match q [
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
