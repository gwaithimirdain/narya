option dtt

{` Transport along e in a d-instantiation of a glue type, in display type theory. `}
{` Transport along e in a q-instantiation of a glue type. `}
def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def isContr (A : Type) : Type ≔ sig (
  center : A,
  contract : (a : A) → Id A a center )

def iscontr_idfrom (A : Type) (a0 : A) : isContr (Σ A (a1 ↦ Id A a0 a1))
  ≔ (
  center ≔ (a0, refl a0),
  contract ≔ a1_a2 ↦
    let a1 ≔ a1_a2 .fst in
    let a2 ≔ a1_a2 .snd in
    (refl ((z ↦ Id A z a0) : A → Type) a2 .trr (refl a0),
     sym (refl ((z ↦ Id A z a0) : A → Type) a2 .liftr (refl a0))))

def is11 (A B : Type) (R : A → B → Type) : Type ≔ sig (
  contrr : (a : A) → isContr (Σ B (b ↦ R a b)),
  contrl : (b : B) → isContr (Σ A (a ↦ R a b)) )

{` A 1-1 correspondence gives an identification of types by gluing, whose arguments are its components. `}
def glue11 (A B : Type) (R : A → B → Type) (re : is11 A B R) : Id Type A B
  ≔ glue A B R (a ↦ re .contrr a .center .fst)
      (a ↦ re .contrr a .center .snd)
      (a b r ↦ re .contrr a .contract (b, r) .fst)
      (a b r ↦ re .contrr a .contract (b, r) .snd)
      (b ↦ re .contrl b .center .fst) (b ↦ re .contrl b .center .snd)
      (a b r ↦ re .contrl b .contract (a, r) .fst)
      (a b r ↦ re .contrl b .contract (a, r) .snd)

def univalence (A B : Type) (f : A → B)
  (fe : (b : B) → isContr (Σ A (a ↦ Id B (f a) b)))
  : Id Type A B
  ≔ glue11 A B (a b ↦ Id B (f a) b)
      (contrr ≔ a ↦ iscontr_idfrom B (f a), contrl ≔ fe)

axiom A : Type

axiom B : Type

axiom f : A → B

axiom fe : (b : B) → isContr (Σ A (a ↦ Id B (f a) b))

def G ≔ univalence A B f fe

axiom b : B

def GxB (x : A) : Type ≔ G x b

axiom a : A

axiom ad : A⁽ᵈ⁾ a

axiom r : G a b

axiom s : GxB⁽ᵈ⁾ ad r

axiom a' : A

axiom ea : Id A a a'

axiom ad' : A⁽ᵈ⁾ a'

axiom ead : refl ((x : A) ↦ A⁽ᵈ⁾ x) ea ad ad'

axiom r' : G a' b

axiom er : refl ((x : A) ↦ G x b) ea r r'

def H ≔ refl ((x : A) (xd : A⁽ᵈ⁾ x) (y : G x b) ↦ GxB⁽ᵈ⁾ xd y) ea ead er

echo H .trr s .unglue

echo H .liftr s .unglue
