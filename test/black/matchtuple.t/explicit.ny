def bool : Type ≔ data [ true. | false. ]

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

{` With an explicit motive, the discriminee needn't be a variable, and the match synthesizes. `}
def ind (A B : Type) (P : prod A B → Type) (f : (a : A) (b : B) → P (a, b))
  (g : bool → prod A B) (t : bool)
  ≔ match g t return v ↦ P v [ (a, b) ↦ f a b ]

def ind_tuple (A B : Type) (P : prod A B → Type)
  (f : (a : A) (b : B) → P (a, b)) (a : A) (b : B)
  : Id (P (a, b)) (ind A B P f (_ ↦ (a, b)) true.) (f a b)
  ≔ refl (f a b)

def nested (P : bool → Type) (Q : Σ bool P → Type) (u : Σ bool P)
  (x : (p : P true.) → Q (true., p)) (y : (p : P false.) → Q (false., p))
  : Q u
  ≔ match u return v ↦ Q v [ (true., p) ↦ x p | (false., p) ↦ y p ]

def ind0 (A B : Type) (P : prod A B → Type)
  (f : (a : A) (b : B) → P (a, b)) (u : prod A B)
  : P u
  ≔ match u return v ↦ P v [ (a, b) ↦ f a b ]

{` A higher-dimensional explicit motive is a type family over the instantiated type of the discriminee, since its boundary behaves like a parameter. `}
def higher (A B : Type) (P : prod A B → Type)
  (f : (a : A) (b : B) → P (a, b)) (u0 u1 : prod A B)
  (u2 : Id (prod A B) u0 u1)
  : Id P u2 (ind0 A B P f u0) (ind0 A B P f u1)
  ≔ match u2 return v ↦ Id P v (ind0 A B P f u0) (ind0 A B P f u1) [
| (a, b) ⤇ refl f a.2 b.2]

def higher_tuple (A B : Type) (P : prod A B → Type)
  (f : (a : A) (b : B) → P (a, b)) (a0 a1 : A) (a2 : Id A a0 a1)
  (b0 b1 : B) (b2 : Id B b0 b1)
  : Id (Id P {(a0, b0)} {(a1, b1)} (a2, b2) (f a0 b0) (f a1 b1))
      (higher A B P f (a0, b0) (a1, b1) (a2, b2)) (refl f a2 b2)
  ≔ refl (refl f a2 b2)

{` The discriminee needn't be a variable. `}
def higher_app (A B : Type) (P : prod A B → Type)
  (f : (a : A) (b : B) → P (a, b)) (g0 g1 : bool → prod A B)
  (g2 : Id (bool → prod A B) g0 g1) (t : bool)
  : Id P (g2 (refl t)) (ind0 A B P f (g0 t)) (ind0 A B P f (g1 t))
  ≔ match g2 (refl t)
        return v ↦ Id P v (ind0 A B P f (g0 t)) (ind0 A B P f (g1 t)) [
| (a, b) ⤇ refl f a.2 b.2]

{` A square. `}
def swp (A B : Type) : prod A B → prod B A ≔ u ↦ (u .snd, u .fst)

def sqswap (A B : Type)
  : Id (Id (prod A B → prod B A) (swp A B) (swp A B)) (refl (swp A B))
      (refl (swp A B))
  ≔ u ⤇
      match u
          return _ ↦
                 Id (Id (prod B A)) (refl (swp A B) u.02)
                   (refl (swp A B) u.12) (refl (swp A B) u.20)
                   (refl (swp A B) u.21) [ (a, b) ⤇ (b.22, a.22) ]

def sqswap_eta (A B : Type)
  : Id
      (Id (Id (prod A B → prod B A) (swp A B) (swp A B)) (refl (swp A B))
         (refl (swp A B))) (sqswap A B) (swp⁽ᵉᵉ⁾ A⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾)
  ≔ refl (sqswap A B)

{` A nested pattern on a discriminee that isn't a variable needs an explicit motive for the inner match to refine. `}
def nested_app (Q : bool → Type) (P : Σ bool Q → Type)
  (x : (q : Q true.) → P (true., q)) (y : (q : Q false.) → P (false., q))
  (g : bool → Σ bool Q) (t : bool)
  : P (g t)
  ≔ match g t return v ↦ P v [ (true., q) ↦ x q | (false., q) ↦ y q ]
