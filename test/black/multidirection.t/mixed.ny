option parametric p (rel, Br) ≔ 2 and parametric d (dr) ≔ 1 and parametric c (cr) ≔ 0

axiom A : Type
axiom a : A
axiom f : A → A

{` Each direction has its own reflexivity names, and higher observational type theory's are always present. `}
echo refl a
echo rel a
echo dr a
echo cr a

{` A degeneracy applied outside another adds its direction outermost. `}
echo refl (rel a)
echo rel (refl a)
echo dr (rel a)
echo A⁽ᵈᵖ⁾
echo A⁽ᵈᶜ⁾

{` Symmetries permute positions, each of which keeps its direction. `}
echo sym (refl (rel a))
echo (rel a)⁽¹ᵉ⁾
echo (rel a)⁽ᵉ¹⁾
echo (refl (rel a))⁽²ᵈ¹⁾

{` Higher functions in several directions at once, with cube variables whose faces have arities 2 and 1, or 2 and 0. `}
echo f⁽ᵖᵈ⁾
def h : (A → A)⁽ᵖᵈ⁾ (dr f) (dr f) (rel f) ≔ x ⤇ f⁽ᵖᵈ⁾ x.21
echo h (dr (rel a))
echo f⁽ᵉᶜ⁾
def k : (A → A)⁽ᵉᶜ⁾ (cr f) (cr f) . ≔ x ⤇ f⁽ᵉᶜ⁾ x.20
echo k a⁽ᵉᶜ⁾

{` A non-discrete datatype. `}
def List (X : Type) : Type ≔ data [ nil. | cons. (x : X) (xs : List X) ]
axiom X : Type
axiom x : X
echo rel (cons. x nil. : List X)
echo refl (rel (cons. x nil. : List X))
echo dr (cons. x nil. : List X)
echo cr (cons. x nil. : List X)
echo List⁽ᵖ⁾ (rel X)
echo List⁽ᵈ⁾ (dr X)
echo List⁽ᶜ⁾ (cr X)
echo List⁽ᵖᵉ⁾ (refl (rel X))

{` Higher-dimensional types can be defined directly in the added directions, though not in that of higher observational type theory. `}
def Gel (A B : Type) (R : A → B → Type) : Br Type A B ≔ sig ( a .ungel : R a.0 a.1 )
axiom B : Type
axiom R : A → B → Type
axiom b : B
axiom r : R a b
echo (ungel ≔ r) : Gel A B R a b
