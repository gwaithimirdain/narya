option parametric p (rel, Br) ≔ 2

{` A codatatype with higher fields in a direction of parametricity is fibrant in the direction of HOTT, and its transport and lifting compute on the higher fields by transporting and lifting in their types. `}
axiom A : Type

def S : Type ≔ codata [
| x .a : A
| x .r.p : Br A (x.0 .a) (x.1 .a)
| x .s.p : Id (Br A (x.0 .a) (x.1 .a)) (x.2 .r) (x.2 .r) ]

axiom s0 : S

axiom s1 : S

axiom s2 : Br S s0 s1

def T : S → S ≔ x ↦ refl S .trr x

def T2 : Br S (T s0) (T s1) ≔ rel T s2

echo T2 .r

echo T2 .s

def T2s : Id (Br A (T s0 .a) (T s1 .a)) (T2 .r) (T2 .r) ≔ T2 .s

def L : (x : S) → refl S x (T x) ≔ x ↦ refl S .liftr x

echo rel L s2 .r.2

def U : S → S ≔ x ↦ refl S .trl x

echo rel U s2 .r

def M : (x : S) → refl S (U x) x ≔ x ↦ refl S .liftl x

echo rel M s2 .r.2

{` Higher fields of higher dimension, and their symmetric instances. `}
def S2 : Type ≔ codata [ x .q.pp : A ]

axiom t00 : S2

axiom t01 : S2

axiom t02 : Br S2 t00 t01

axiom t10 : S2

axiom t11 : S2

axiom t12 : Br S2 t10 t11

axiom t20 : Br S2 t00 t10

axiom t21 : Br S2 t01 t11

axiom t22 : S2⁽ᵖᵖ⁾ t02 t12 t20 t21

def T' : S2 → S2 ≔ x ↦ refl S2 .trr x

echo T'⁽ᵖᵖ⁾ t22 .q.12

echo T'⁽ᵖᵖ⁾ t22 .q.21

{` The computed values are the expected ones, with the expected types (checked by giving the values explicitly, so that their types are synthesized independently). `}
def c0 : Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))
  ≔ A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r)

def c0eq : Id (Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))) (T2 .r) c0
  ≔ refl c0

def c0s_ty : Type
  ≔ A⁽ᵖᵉ⁾ (A⁽ᵉᵉ⁾ .trr.1 (refl s0 .a)) (A⁽ᵉᵉ⁾ .trr.1 (refl s1 .a)) c0 c0

def c0s : c0s_ty
  ≔ A⁽ᵖᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ .liftr.1 (refl s0 .a)))
        (sym (A⁽ᵉᵉ⁾ .liftr.1 (refl s1 .a)))
        (A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .liftr (s2 .r))
        (A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .liftr (s2 .r))
      .trr (s2 .s)

def c0seq : Id c0s_ty (T2 .s) c0s ≔ refl c0s

def c1_ty : Type
  ≔ A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) (s2 .r) c0

def c1 : c1_ty
  ≔ A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .liftr (s2 .r)

def c1eq : Id c1_ty (rel L s2 .r.2) c1 ≔ refl c1

{` Transport and lifting also compute on the higher fields of identity types, such as Id S x y as a type in its own right, and of their identity types. `}
axiom x : S

axiom y : S

axiom e0 : Id S x y

axiom e1 : Id S x y

axiom e2 : Br (Id S x y) e0 e1

def Te : Id S x y → Id S x y ≔ e ↦ refl (Id S x y) .trr e

echo rel Te e2 .r.2

def d0_ty : Type
  ≔ A⁽ᵖᵉ⁾ (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .trr (e0 .a))
      (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .trr (e1 .a)) (rel x .r) (rel y .r)

def d0 : d0_ty
  ≔ A⁽ᵖᵉᵉ⁾ (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .liftr (e0 .a))
        (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .liftr (e1 .a)) (x⁽ᵖᵉ⁾ .r.1)
        (y⁽ᵖᵉ⁾ .r.1)
      .trr (e2⁽²¹⁾ .r.1)

def d0eq : Id d0_ty (rel Te e2 .r.2) d0 ≔ refl d0

def Le : (e : Id S x y) → Id (Id S x y) e (Te e)
  ≔ e ↦ refl (Id S x y) .liftr e

def d1_ty : Type
  ≔ A⁽ᵖᵉᵉ⁾ (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .liftr (e0 .a))
      (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .liftr (e1 .a)) (x⁽ᵖᵉ⁾ .r.1)
      (y⁽ᵖᵉ⁾ .r.1) (e2⁽²¹⁾ .r.1) d0

def d1 : d1_ty
  ≔ A⁽ᵖᵉᵉ⁾ (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .liftr (e0 .a))
        (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .liftr (e1 .a)) (x⁽ᵖᵉ⁾ .r.1)
        (y⁽ᵖᵉ⁾ .r.1)
      .liftr (e2⁽²¹⁾ .r.1)

def d1eq : Id d1_ty (rel Le e2 .r.3) d1 ≔ refl d1

def d0s_ty : Type
  ≔ A⁽ᵖᵉᵉ⁾ (sym (A⁽ᵉᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) .trr.1 (refl e0 .a)))
      (sym (A⁽ᵉᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) .trr.1 (refl e1 .a))) d0 d0
      (rel x .s) (rel y .s)

def d0s : d0s_ty
  ≔ A⁽ᵖᵉᵉᵉ⁾ (A⁽ᵉᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) .liftr.1 (refl e0 .a))⁽³¹²⁾
        (A⁽ᵉᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) .liftr.1 (refl e1 .a))⁽³¹²⁾ d1 d1
        (x⁽ᵖᵉ⁾ .s.1) (y⁽ᵖᵉ⁾ .s.1)
      .trr (e2⁽²¹⁾ .s.1)

def d0seq : Id d0s_ty (rel Te e2 .s.2) d0s ≔ refl d0s

axiom f0 : Id S x y

axiom f1 : Id S x y

axiom f2 : Br (Id S x y) f0 f1

axiom q0 : Id (Id S x y) e0 f0

axiom q1 : Id (Id S x y) e1 f1

axiom q2 : Br (Id (Id S x y)) e2 f2 q0 q1

def Tq : (e f : Id S x y) → Id (Id S x y) e f → Id (Id S x y) e f
  ≔ e f q ↦ refl (Id (Id S x y) e f) .trr q

def Lq
  : (e f : Id S x y) (q : Id (Id S x y) e f)
    → Id (Id (Id S x y) e f) q (Tq e f q)
  ≔ e f q ↦ refl (Id (Id S x y) e f) .liftr q

def g0_ty : Type
  ≔ A⁽ᵖᵉᵉ⁾
      (A⁽ᵉᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) (refl e0 .a) (refl f0 .a) .trr (q0 .a))
      (A⁽ᵉᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) (refl e1 .a) (refl f1 .a) .trr (q1 .a))
      (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1) (e2⁽²¹⁾ .r.1) (f2⁽²¹⁾ .r.1)

def g_fam
  ≔ A⁽ᵖᵉᵉᵉ⁾
      (A⁽ᵉᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) (refl e0 .a) (refl f0 .a)
       .liftr (q0 .a))
      (A⁽ᵉᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) (refl e1 .a) (refl f1 .a)
       .liftr (q1 .a)) (x⁽ᵖᵉᵉ⁾ .r.1) (y⁽ᵖᵉᵉ⁾ .r.1) (e2⁽²¹ᵉ⁾ .r.1)
      (f2⁽²¹ᵉ⁾ .r.1)

def g0 : g0_ty ≔ g_fam .trr (q2⁽³¹²⁾ .r.1)

def g0eq : Id g0_ty (rel Tq e2 f2 q2 .r.3) g0 ≔ refl g0

def g1_ty : Type ≔ g_fam (q2⁽³¹²⁾ .r.1) g0

def g1 : g1_ty ≔ g_fam .liftr (q2⁽³¹²⁾ .r.1)

def g1eq : Id g1_ty (rel Lq e2 f2 q2 .r.4) g1 ≔ refl g1
