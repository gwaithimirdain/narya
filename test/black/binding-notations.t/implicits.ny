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
