option modal ≔ spatial

import "modal"

axiom c : C

axiom n : N

` Iterated projections
echo c .next .next .fld

def ♯ (A :♯| Type) : Type ≔ sig ( (_ :♭| _) .♯ : A )

def ♯_mult (A :♯| Type) (x : ♯ (♯ A)) : ♯ A ≔ (♯ ≔ x .♯ .♯)

` Nonmodal projections before and after modal ones, including positional ones
def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

axiom p : prod N C

echo p .snd .next .fld

echo p .1 .next .fld

axiom q : ♯ (prod N C)

echo q .♯ .snd .fld

echo q .0 .1 .fld

` Applications, including to modal arguments, and with dependent types
axiom f : N → C

echo f n .next .fld

axiom g : (A :♯| Type) (a :♯| A) (k :♭| N) → prod (♯ A) C

echo g N n 0 .fst .♯

echo g N n 0 .snd .fld

axiom h : prod N (N → N → C)

echo h .snd n 0 .fld

` The parameters of the type can depend on the argument
axiom Vec : N → Type

axiom k : (m : N) → ♯ (Vec m)

echo k 0 .♯

` Higher-dimensional heads
axiom d : C

axiom e : Id C c d

echo e .next .fld

echo refl c .next .fld

axiom m : N

axiom nm : Id N n m

echo refl f nm .next .fld

echo refl f {n} {m} nm .fld

echo refl (f n) .fld

echo refl (refl f) (refl nm) .next .fld

echo sym (refl (refl f) (refl nm)) .fld

echo refl g (refl N) nm (refl n) .snd .fld

echo refl g {N} {N} (refl N) {n} {m} nm {n} {n} (refl n) .fst .♯

` Fibrancy fields of a universe
def F : N → Type ≔ _ ↦ C

echo refl F nm .trr c .fld
