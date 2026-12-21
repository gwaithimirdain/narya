{` The arguments of glue other than A, B and R, collected in a record. `}
def GlueArgs (A B : Type) (R : A → B → Type) : Type ≔ sig (
  trr : A → B,
  liftr : (a : A) → R a (trr a),
  utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a),
  uliftr : (a : A) (b : B) (r : R a b) → Id (R a) (utrr a b r) r (liftr a),
  trl : B → A,
  liftl : (b : B) → R (trl b) b,
  utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b),
  uliftl
  : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b) )

def glueA (A B : Type) (R : A → B → Type) (g : GlueArgs A B R) : Id Type A B
  ≔ glue A B R (g .trr) (g .liftr) (g .utrr) (g .uliftr) (g .trl) (g .liftl)
      (g .utrl) (g .uliftl)

axiom A : Type
axiom B : Type
axiom R : A → B → Type
axiom Rb : GlueArgs A B R

axiom a : A

def glue.trr : Id B (glueA A B R Rb .trr a) (Rb .trr a) ≔ refl _

def glue.liftr
  : Id (R a (glueA A B R Rb .trr a)) (glueA A B R Rb .liftr a .unglue)
      (Rb .liftr a)
  ≔ refl _

axiom b : B

def glue.trl : Id A (glueA A B R Rb .trl b) (Rb .trl b) ≔ refl _

def glue.liftl
  : Id (R (glueA A B R Rb .trl b) b) (glueA A B R Rb .liftl b .unglue)
      (Rb .liftl b)
  ≔ refl _
