axiom A : Type
axiom a : A
axiom B : Type
axiom f : A → B
axiom a0 : A
axiom a1 : A
axiom a2 : Id A a0 a1

def ℕ : Type ≔ data [ zero. | suc. (_ : ℕ) ]
def Prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

{` The type makes a non-synthesizing argument synthesize `}
echo refl {ℕ} 3
echo refl {ℕ} (suc. zero.)
echo refl {Prod A B} (a, f a)
echo refl {A} a

{` The same as an ascription `}
echo refl (3 : ℕ)

{` Further arguments and fields come after the explicit argument `}
echo refl {A → B} f a2
echo refl {A → B} f {a0} {a1} a2
echo refl {A → B} (x ↦ f x) {a0} {a1} a2
echo ap {A → B} (x ↦ f x) a2
echo refl {Prod A B} (a, f a) .snd
echo Id {Type} A a0 a1
echo Id {A → Type} (_ ↦ B) a2 (f a0) (f a1)

{` Nested, and for higher-dimensional arguments `}
echo refl {Id ℕ 3 3} (refl {ℕ} 3)
echo refl {Id A a0 a1} a2

{` In checking position `}
def r : Id ℕ 1 1 ≔ refl {ℕ} 1
def s : Id (A → B) f f ≔ refl {A → B} (x ↦ f x)

{` In a variable context `}
def t (X : Type) (x : X) : Id X x x ≔ refl {X} x
