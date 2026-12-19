option parametric p (rel, Br) ≔ 2
and parametric q (qrel, Qr) ≔ 2

import "isfibrant"
import "bookhott"
import "hott_bookhott"

{` Since identity types compute only up to definitional isomorphism, in order to prove that anything is fibrant by corecursion, we need to be able to transport fibrancy across definitional isomorphisms.  In fact, we can transport it across any Book-HoTT equivalence defined using the Martin-Lof identity type. `}

def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def id_Σ_iso (A0 : Type) (A1 : Type) (A2 : Br Type A0 A1) (B0 : A0 → Type)
  (B1 : A1 → Type) (B2 : (A2 ⇒ rel Type) B0 B1) (a0 : A0) (a1 : A1)
  (b0 : B0 a0) (b1 : B1 a1)
  : Σ (A2 a0 a1) (a2 ↦ B2 a2 b0 b1) ≅ Br Σ A2 B2 (a0, b0) (a1, b1)
  ≔ (
  to ≔ u ↦ (u .fst, u .snd),
  fro ≔ v ↦ (v .fst, v .snd),
  to_fro ≔ _ ↦ rfl.,
  fro_to ≔ _ ↦ rfl.,
  to_fro_to ≔ _ ↦ rfl.)

def qr_Σ_iso (A0 : Type) (A1 : Type) (A2 : Qr Type A0 A1) (B0 : A0 → Type)
  (B1 : A1 → Type) (B2 : (A2 ⇒ qrel Type) B0 B1) (a0 : A0) (a1 : A1)
  (b0 : B0 a0) (b1 : B1 a1)
  : Σ (A2 a0 a1) (a2 ↦ B2 a2 b0 b1) ≅ Qr Σ A2 B2 (a0, b0) (a1, b1)
  ≔ (
  to ≔ u ↦ (u .fst, u .snd),
  fro ≔ v ↦ (v .fst, v .snd),
  to_fro ≔ _ ↦ rfl.,
  fro_to ≔ _ ↦ rfl.,
  to_fro_to ≔ _ ↦ rfl.)

def 𝕗Σ (A : Type) (B : A → Type) (𝕗A : isFibrant A)
  (𝕗B : (x : A) → isFibrant (B x))
  : isFibrant (Σ A B)
  ≔ [
| .trr.p ↦ u0 ↦ (
    𝕗A.2 .trr (u0 .fst),
    𝕗B.2 (𝕗A.2 .liftr (u0 .fst)) .trr (u0 .snd))
| .trl.p ↦ u1 ↦ (
    𝕗A.2 .trl (u1 .fst),
    𝕗B.2 (𝕗A.2 .liftl (u1 .fst)) .trl (u1 .snd))
| .liftr.p ↦ u0 ↦ (
    𝕗A.2 .liftr (u0 .fst),
    𝕗B.2 (𝕗A.2 .liftr (u0 .fst)) .liftr (u0 .snd))
| .liftl.p ↦ u1 ↦ (
    𝕗A.2 .liftl (u1 .fst),
    𝕗B.2 (𝕗A.2 .liftl (u1 .fst)) .liftl (u1 .snd))
| .id.p ↦ u0 u1 ↦
    𝕗eqv (Σ (A.2 (u0 .fst) (u1 .fst)) (a2 ↦ B.2 a2 (u0 .snd) (u1 .snd)))
      (Br Σ A.2 B.2 u0 u1)
      (id_Σ_iso A.0 A.1 A.2 B.0 B.1 B.2 (u0 .fst) (u1 .fst) (u0 .snd)
         (u1 .snd))
      (𝕗Σ (A.2 (u0 .fst) (u1 .fst)) (a2 ↦ B.2 a2 (u0 .snd) (u1 .snd))
         (𝕗A.2 .id (u0 .fst) (u1 .fst))
         (a2 ↦ 𝕗B.2 a2 .id (u0 .snd) (u1 .snd)))
| .idq.q ↦ u0 u1 ↦
    𝕗eqv (Σ (A.2 (u0 .fst) (u1 .fst)) (a2 ↦ B.2 a2 (u0 .snd) (u1 .snd)))
      (Qr Σ A.2 B.2 u0 u1)
      (qr_Σ_iso A.0 A.1 A.2 B.0 B.1 B.2 (u0 .fst) (u1 .fst) (u0 .snd)
         (u1 .snd))
      (𝕗Σ (A.2 (u0 .fst) (u1 .fst)) (a2 ↦ B.2 a2 (u0 .snd) (u1 .snd))
         (𝕗A.2 .idq (u0 .fst) (u1 .fst))
         (a2 ↦ 𝕗B.2 a2 .idq (u0 .snd) (u1 .snd)))]

def Σ𝕗 (A : Fib) (B : A .t → Fib) : Fib ≔ (
  t ≔ Σ (A .t) (a ↦ B a .t),
  f ≔ 𝕗Σ (A .t) (a ↦ B a .t) (A .f) (a ↦ B a .f))

def Gel (A B : Type) (R : A → B → Type) : Br Type A B ≔ sig (
  a .ungel : R a.0 a.1 )

def Gel_iso (A B : Type) (R : A → B → Type) (a : A) (b : B)
  : R a b ≅ Gel A B R a b
  ≔ (
  to ≔ r ↦ (r,),
  fro ≔ g ↦ g .0,
  to_fro ≔ _ ↦ rfl.,
  fro_to ≔ _ ↦ rfl.,
  to_fro_to ≔ _ ↦ rfl.)

def 𝕗Gel (A B : Type) (R : A → B → Type)
  (𝕗R : (a : A) (b : B) → isFibrant (R a b)) (a : A) (b : B)
  : isFibrant (Gel A B R a b)
  ≔ 𝕗eqv (R a b) (Gel A B R a b) (Gel_iso A B R a b) (𝕗R a b)

