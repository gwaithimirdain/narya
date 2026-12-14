option parametric p (rel, Br) ≔ 2

def Gel (A B : Type) (R : A → B → Type) : Br Type A B ≔ sig (
  a .ungel : R a.0 a.1 )

{` A higher-dimensional split of a Gel-like record type splits only the faces of the discriminee that belong to it; the others, here in A and B, behave like parameters. `}
def ungel (A B : Type) (R : A → B → Type) (a0 a1 : A) (a2 : Br A a0 a1)
  (b0 b1 : B) (b2 : Br B b0 b1) (g0 : Gel A B R a0 b0)
  (g1 : Gel A B R a1 b1) (g2 : rel (Gel A B R) a2 b2 g0 g1)
  : rel R a2 b2 (g0 .ungel) (g1 .ungel)
  ≔ match g2 [ (r,) ⤇ r.2 ]

def ungel_eta (A B : Type) (R : A → B → Type) (a0 a1 : A) (a2 : Br A a0 a1)
  (b0 b1 : B) (b2 : Br B b0 b1) (g0 : Gel A B R a0 b0)
  (g1 : Gel A B R a1 b1) (g2 : rel (Gel A B R) a2 b2 g0 g1)
  : Br (rel R a2 b2 (g0 .ungel) (g1 .ungel))
      (ungel A B R a0 a1 a2 b0 b1 b2 g0 g1 g2) (g2 .ungel)
  ≔ rel (g2 .ungel)

{` An explicit motive is a type family over the instantiated type of the discriminee. `}
def ungel_motive (A B : Type) (R : A → B → Type) (a0 a1 : A)
  (a2 : Br A a0 a1) (b0 b1 : B) (b2 : Br B b0 b1) (g0 : Gel A B R a0 b0)
  (g1 : Gel A B R a1 b1) (g2 : rel (Gel A B R) a2 b2 g0 g1)
  ≔ match g2 return _ ↦ rel R a2 b2 (g0 .ungel) (g1 .ungel) [ (r,) ⤇ r.2 ]

def ungel_motive_eta (A B : Type) (R : A → B → Type) (a0 a1 : A)
  (a2 : Br A a0 a1) (b0 b1 : B) (b2 : Br B b0 b1) (g0 : Gel A B R a0 b0)
  (g1 : Gel A B R a1 b1) (g2 : rel (Gel A B R) a2 b2 g0 g1)
  : Br (rel R a2 b2 (g0 .ungel) (g1 .ungel))
      (ungel_motive A B R a0 a1 a2 b0 b1 b2 g0 g1 g2) (g2 .ungel)
  ≔ rel (g2 .ungel)
