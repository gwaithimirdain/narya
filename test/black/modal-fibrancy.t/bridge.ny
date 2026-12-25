option parametric p (rel, Br) ≔ 2 and modal ≔ spatial

{` A one-dimensional codatatype with a modal field. `}

axiom X : Type

axiom A : Type

axiom B : Type

def G : Br Type A B ≔ codata [ (z :♭| _) .g : X ]

axiom a0 : A

axiom b0 : B

axiom z0 : G a0 b0

axiom a1 : A

axiom b1 : B

axiom z1 : G a1 b1

axiom a2 : Id A a0 a1

axiom b2 : Id B b0 b1

axiom w : refl G a2 b2 z0 z1

echo (refl G a2 b2 .trr z0 :♭| _) .g

echo (refl G a2 b2 .liftr z0 :♭| _) .g

echo (refl (refl G a2 b2 z0 z1) .trr w :♭| _) .g

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ X

def v0 : ty0 ≔ (G⁽ᵉ⁾ a2 b2 .trr z0 :♭| _) .g

def ck0 : Id ty0 ((refl G a2 b2 .trr z0 :♭| _) .g) v0 ≔ refl v0

def ty1 : Type ≔ Id X ((z0 :♭| _) .g) ((G⁽ᵉ⁾ a2 b2 .trr z0 :♭| _) .g)

def v1 : ty1 ≔ (G⁽ᵉ⁾ a2 b2 .liftr z0 :♭| _) .g

def ck1 : Id ty1 ((refl G a2 b2 .liftr z0 :♭| _) .g) v1 ≔ refl v1

def ty2 : Type ≔ Id X ((z0 :♭| _) .g) ((z1 :♭| _) .g)

def v2 : ty2
  ≔ (G⁽ᵉᵉ⁾ (refl a2) (refl b2) (refl z0) (refl z1) .trr w :♭| _) .g

def ck2 : Id ty2 ((refl (refl G a2 b2 z0 z1) .trr w :♭| _) .g) v2 ≔ refl v2
