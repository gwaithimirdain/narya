option parametric p (rel, Br) ≔ 2

import "isfibrant"
import "fibrant_types"
import "bookhott"
import "hott_bookhott"

{` Contractibility `}
def isContr (A : Fib) : Type ≔ sig (
  center : A .t,
  contract : (a : A .t) → Br (A .t) a center )

def iscontr_idfrom (A : Fib) (a0 : A .t)
  : isContr (Σ𝕗 A (a1 ↦ Id𝕗 A a0 a1))
  ≔ (
  center ≔ (a0, rel a0),
  contract ≔ a1_a2 ↦
    let a1 ≔ a1_a2 .fst in
    let a2 ≔ a1_a2 .snd in
    (rel ((z ↦ Id𝕗 A z a0) : A .t → Fib) a2 .f .trr (rel a0),
     sym (rel ((z ↦ Id𝕗 A z a0) : A .t → Fib) a2 .f .liftr (rel a0))))

def iscontr_idto (A : Fib) (a1 : A .t) : isContr (Σ𝕗 A (a0 ↦ Id𝕗 A a0 a1))
  ≔ (
  center ≔ (a1, rel a1),
  contract ≔ a0_a2 ↦
    let a0 ≔ a0_a2 .fst in
    let a2 ≔ a0_a2 .snd in
    (a2, conn A a0 a1 a2))

def iscontr_eqv (A B : Fib) (e : A .t ≅ B .t) (cA : isContr A) : isContr B
  ≔ (
  center ≔ e .to (cA .center),
  contract ≔ b ↦
    eq.trr (B .t) (y ↦ rel B .t y (e .to (cA .center))) (e .to (e .fro b))
      b (e .to_fro b) (rel (e .to) (cA .contract (e .fro b))))

{` 1-1 correspondences `}

{` A correspondence is 1-1 if it is unique in both directions. `}
def is11 (A B : Fib) (R : A .t → B .t → Fib) : Type ≔ sig (
  contrr : (a : A .t) → isContr (Σ𝕗 B (b ↦ R a b)),
  contrl : (b : B .t) → isContr (Σ𝕗 A (a ↦ R a b)) )

{` A 1-1 correspondence induces another one on identity types.  This is where the real work of univalence lies. `}
def is11_Id (A0 A1 : Fib) (A2 : Br Fib A0 A1) (B0 B1 : Fib)
  (B2 : Br Fib B0 B1) (R0 : A0 .t → B0 .t → Fib) (re0 : is11 A0 B0 R0)
  (R1 : A1 .t → B1 .t → Fib) (re1 : is11 A1 B1 R1)
  (R2 : Br ((X Y ↦ (X .t → Y .t → Fib)) : (X Y : Fib) → Type) A2 B2 R0 R1)
  (re2 : rel is11 A2 B2 R2 re0 re1) (a0 : A0 .t) (a1 : A1 .t) (b0 : B0 .t)
  (b1 : B1 .t) (r0 : R0 a0 b0 .t) (r1 : R1 a1 b1 .t)
  : is11 (Idd𝕗 A0 A1 A2 a0 a1) (Idd𝕗 B0 B1 B2 b0 b1)
      (a2 b2 ↦ (R2 a2 b2 .t r0 r1, R2 a2 b2 .f .id r0 r1))
  ≔ (
  contrr ≔ a2 ↦
    let S : (y0 : B0 .t) (y1 : B1 .t) → R0 a0 y0 .t → R1 a1 y1 .t → Fib
      ≔ y0 y1 z0 z1 ↦
        Σ𝕗 (Idd𝕗 B0 B1 B2 y0 y1)
          (y2 ↦ Idd𝕗 (R0 a0 y0) (R1 a1 y1) (R2 a2 y2) z0 z1) in
    let b0' : B0 .t ≔ re0 .contrr a0 .center .fst in
    let b1' : B1 .t ≔ re1 .contrr a1 .center .fst in
    let r0' : R0 a0 b0' .t ≔ re0 .contrr a0 .center .snd in
    let r1' : R1 a1 b1' .t ≔ re1 .contrr a1 .center .snd in
    let u : S b0' b1' r0' r1' .t ≔ (
      re2 .contrr a2 .center .fst,
      re2 .contrr a2 .center .snd) in
    let p0 : Br B0 .t b0 b0' ≔ re0 .contrr a0 .contract (b0, r0) .fst in
    let p1 : Br B1 .t b1 b1' ≔ re1 .contrr a1 .contract (b1, r1) .fst in
    let q0 : Br (R0 a0) p0 .t r0 r0'
      ≔ re0 .contrr a0 .contract (b0, r0) .snd in
    let q1 : Br (R1 a1) p1 .t r1 r1'
      ≔ re1 .contrr a1 .contract (b1, r1) .snd in
    (rel S p0 p1 q0 q1 .f .trl u,
     v2 ↦
       let w
         ≔ re2
             .contrr a2
             .contract {(b0, r0)} {(b1, r1)} (v2 .fst, v2 .snd) in
       S⁽ᵖᵖ⁾ (sym (rel p0)) (sym (rel p1)) (sym (rel q0)) (sym (rel q1))
         .f
         .id.1 {v2} {u} (sym w .fst, sym w .snd)
           (rel S p0 p1 q0 q1 .f .liftl u)
         .trl (rel u)),
  contrl ≔ b2 ↦
    let S : (x0 : A0 .t) (x1 : A1 .t) → R0 x0 b0 .t → R1 x1 b1 .t → Fib
      ≔ x0 x1 z0 z1 ↦
        Σ𝕗 (Idd𝕗 A0 A1 A2 x0 x1)
          (x2 ↦ Idd𝕗 (R0 x0 b0) (R1 x1 b1) (R2 x2 b2) z0 z1) in
    let a0' : A0 .t ≔ re0 .contrl b0 .center .fst in
    let a1' : A1 .t ≔ re1 .contrl b1 .center .fst in
    let r0' : R0 a0' b0 .t ≔ re0 .contrl b0 .center .snd in
    let r1' : R1 a1' b1 .t ≔ re1 .contrl b1 .center .snd in
    let u : S a0' a1' r0' r1' .t ≔ (
      re2 .contrl b2 .center .fst,
      re2 .contrl b2 .center .snd) in
    let p0 : Br A0 .t a0 a0' ≔ re0 .contrl b0 .contract (a0, r0) .fst in
    let p1 : Br A1 .t a1 a1' ≔ re1 .contrl b1 .contract (a1, r1) .fst in
    let q0 : Br R0 p0 (rel b0) .t r0 r0'
      ≔ re0 .contrl b0 .contract (a0, r0) .snd in
    let q1 : Br R1 p1 (rel b1) .t r1 r1'
      ≔ re1 .contrl b1 .contract (a1, r1) .snd in
    (rel S p0 p1 q0 q1 .f .trl u,
     v2 ↦
       let w
         ≔ re2
             .contrl b2
             .contract {(a0, r0)} {(a1, r1)} (v2 .fst, v2 .snd) in
       S⁽ᵖᵖ⁾ (sym (rel p0)) (sym (rel p1)) (sym (rel q0)) (sym (rel q1))
         .f
         .id.1 {v2} {u} (sym w .fst, sym w .snd)
           (rel S p0 p1 q0 q1 .f .liftl u)
         .trl (rel u)))

def is11_eqv (A B : Fib) (R S : A .t → B .t → Fib)
  (e : (a : A .t) → (b : B .t) → R a b .t ≅ S a b .t) (re : is11 A B R)
  : is11 A B S
  ≔ (
  contrr ≔ a ↦
    iscontr_eqv (Σ𝕗 B (b ↦ R a b)) (Σ𝕗 B (b ↦ S a b))
      (adjointify (Σ𝕗 B (b ↦ R a b) .t) (Σ𝕗 B (b ↦ S a b) .t)
         (u ↦ (u .0, e a (u .0) .to (u .1)))
         (v ↦ (v .0, e a (v .0) .fro (v .1)))
         (u ↦
          eq.cong (R a (u .0) .t) (Σ (B .t) (b ↦ R a b .t))
            (u1 ↦ (u .0, u1))
            (e a (u .fst) .fro (e a (u .fst) .to (u .snd))) (u .1)
            (e a (u .0) .fro_to (u .1)))
         (v ↦
          eq.cong (S a (v .0) .t) (Σ (B .t) (b ↦ S a b .t))
            (v1 ↦ (v .0, v1))
            (e a (v .fst) .to (e a (v .fst) .fro (v .snd))) (v .1)
            (e a (v .0) .to_fro (v .1)))) (re .contrr a),
  contrl ≔ b ↦
    iscontr_eqv (Σ𝕗 A (a ↦ R a b)) (Σ𝕗 A (a ↦ S a b))
      (adjointify (Σ𝕗 A (a ↦ R a b) .t) (Σ𝕗 A (a ↦ S a b) .t)
         (u ↦ (u .0, e (u .0) b .to (u .1)))
         (v ↦ (v .0, e (v .0) b .fro (v .1)))
         (u ↦
          eq.cong (R (u .0) b .t) (Σ (A .t) (a ↦ R a b .t))
            (u1 ↦ (u .0, u1))
            (e (u .fst) b .fro (e (u .fst) b .to (u .snd))) (u .1)
            (e (u .0) b .fro_to (u .1)))
         (v ↦
          eq.cong (S (v .0) b .t) (Σ (A .t) (a ↦ S a b .t))
            (v1 ↦ (v .0, v1))
            (e (v .fst) b .to (e (v .fst) b .fro (v .snd))) (v .1)
            (e (v .0) b .to_fro (v .1)))) (re .contrl b))
