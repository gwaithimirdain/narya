axiom A : Type
axiom B : A → Type
axiom C : Type

{` The type of a typed binder can be an implicit argument of the head `}
axiom Π : {X : Type} → (X → Type) → Type
notation(1) (x : X) "⇛" Y … ≔ Π {X} (x ↦ Y)
echo (x : A) ⇛ B x
echo Π {A} (x ↦ B x)
echo Π B
echo A ⇛ C

{` An abstraction skips implicit arguments of the head, which are inserted `}
axiom All : {X : Type} → (X → Type) → Type
notation(0) "∀" x "," P … ≔ All (x ↦ P)
echo ∀ x, B x
echo All {A} (x ↦ B x)

{` With implicit arguments displayed, a notation is used only if it displays all of them `}
display implicits ≔ on
echo (x : A) ⇛ B x
echo ∀ x, B x
display implicits ≔ off

{` An abstraction can be an implicit argument of the head `}
axiom c : C
axiom Imp : {P : A → Type} → C → Type
notation(0) "imp" x "," P ";" c ≔ Imp {x ↦ P} c
echo imp x, B x; c
echo Imp {x ↦ B x} c
echo Imp {B} c

{` An abstraction can bind an implicit variable `}
axiom IAll : ({x : A} → Type) → Type
notation(0) "∀ᵢ" x "," P … ≔ IAll ({x} ↦ P)
echo ∀ᵢ x, B x
echo IAll ({x} ↦ B x)

{` Both at once, and implicit and explicit variables together `}
axiom J : {F : {x : A} → A → Type} → C → Type
notation(0) "J" x "," y "," P ";" c ≔ J {{x} y ↦ P} c
echo J x, y, Id A x y; c
display implicits ≔ on
echo J x, y, Id A x y; c

{` An argument with too few abstractions is eta-expanded, with implicit arguments for the implicitly bound variables `}
axiom Q : {x : A} → Type
echo IAll Q
axiom K : {F : {x : A} → A → Type} → C → Type
notation(0) "𝕂" x "," y "," P ";" c ≔ K {{x} y ↦ P} c
axiom F : {x : A} → A → Type
echo K {F} c
axiom a : A
axiom H : A → {x : A} → A → Type
echo K {H a} c
echo K {{x} ↦ H a {x}} c
