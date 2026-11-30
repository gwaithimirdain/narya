Binding notations

  $ narya -v sigma.ny
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/prelude.ny
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom C assumed
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0002]
   ￮ notation «_ × _» defined
  
   ￫ info[I0001]
   ￮ axiom ex assumed
  
   ￫ info[I0002]
   ￮ notation «∃ _ , _» defined
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/prelude.ny (source)
  
  (x : A) × B x
    : Type
  
  A × C
    : Type
  
  (x : A) × (y : A) × Id A x y
    : Type
  
  (x : A) × B x
    : Type
  
   ￫ info[I0000]
   ￮ constant pr defined
  
  pr
    : (p : (x : A) × B x) → A
  
  (x : A) × B x
    : Type
  
  A × C
    : Type
  
   ￫ info[I0000]
   ￮ constant Fam defined
  
   ￫ info[I0001]
   ￮ axiom r assumed
  
  (x : A) × r .fam x
    : Type
  
   ￫ info[I0000]
   ￮ constant AA defined
  
  A × C
    : Type
  
   ￫ info[I0001]
   ￮ axiom x assumed
  
  (x′ : A) × Id A x x′
    : Type
  
  ∃ x , B x
    : Type
  
  ∃ x , B x
    : Type
  
  ∃ 𝑥 , C
    : Type
  
  ∃ x , B x
    : Type
  
   ￫ info[I0001]
   ￮ axiom P assumed
  
  ∃ x′ , P x x′
    : Type
  
  (x′ : A) × P x x′
    : Type
  
   ￫ info[I0001]
   ￮ axiom int assumed
  
   ￫ info[I0002]
   ￮ notation «∫ _ d _» defined
  
  ∫ x d x
    : A
  
   ￫ info[I0001]
   ￮ axiom curry assumed
  
   ￫ info[I0002]
   ￮ notation «λ² _ , _ . _» defined
  
  λ² x , y . x
    : A
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
  λ² x , y . f x y
    : A
  
  λ² z , y . f z y
    : A
  
   ￫ info[I0000]
   ￮ constant Tree defined
  
   ￫ info[I0002]
   ￮ notation «node _ , _» defined
  
   ￫ info[I0000]
   ￮ constant t defined
  
  node x , node y , leaf.
    : Tree
  
   ￫ info[I0001]
   ￮ axiom h assumed
  
   ￫ info[I0000]
   ￮ constant t′ defined
  
  node. h
    : Tree
  

The notations survive compilation

  $ cat >use.ny <<'EOS'
  > import "prelude"
  > echo (x : A) × B x
  > def h : Type ≔ (x : A) × ?
  > EOS
  $ narya -v use.ny 2>&1 | grep -v "^ *$"
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/prelude.ny (compiled)
  (x : A) × B x
    : Type
   ￫ info[I0000]
   ￮ constant h defined, containing 1 hole
   ￫ info[I3003]
   ￮ hole ?0:
     x : A
     ----------------------------------------------------------------------
     Type
   ￫ error[E3002]
   ￮ file use.ny contains open holes

Errors when using binding notations

  $ narya prelude.ny -e "echo ∃ (a b), B a"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo ∃ (a b), B a
     ^ parse error: invalid variable
  
  [1]

  $ narya prelude.ny -e "echo ∃ (x y : A), B x"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo ∃ (x y : A), B x
     ^ parse error: invalid variable
  
  [1]

  $ narya prelude.ny -e "echo (x y : A) × B x"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo (x y : A) × B x
     ^ parse error: invalid variable
  
  [1]

  $ narya prelude.ny -e "echo ∃ {x : A}, B x"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo ∃ {x : A}, B x
     ^ parse error: notation binder can't be implicit
  
  [1]

  $ narya prelude.ny -e "def Tree : Type ≔ data [ leaf. | node. (f : A → Tree) ]" -e "notation(0) \"node\" x \",\" t … ≔ node. (x ↦ t)" -e "def f (t : Tree) : Tree ≔ match t [ leaf. ↦ leaf. | node x, s ↦ leaf. ]"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | def f (t : Tree) : Tree ≔ match t [ leaf. ↦ leaf. | node x, s ↦ leaf. ]
     ^ parse error: a notation that binds variables can't be used in a pattern
  
  [1]

Errors when defining binding notations

  $ narya prelude.ny -e "notation(0) \"∀\" x \",\" P ≔ ex (x x ↦ P)"
   ￫ error[E2207]
   ￮ notation variable 'x' used twice
  
  [1]

  $ narya prelude.ny -e "notation(0) \"∀\" x \",\" P ≔ ex (x ↦ x)"
   ￫ error[E2207]
   ￮ notation variable 'x' used twice
  
  [1]

  $ narya prelude.ny -e "notation(0) \"∀\" (x : X) \",\" P ≔ ex (P ↦ x)"
   ￫ error[E2206]
   ￮ unused notation variable: 'X'
  
  [1]

  $ narya prelude.ny -e "notation(0) \"∀\" (x : X) \",\" P ≔ Σ x (X ↦ P)"
   ￫ error[E2211]
   ￮ invalid binding in notation: variable 'x' of a typed binder must be bound by an abstraction
  
  [1]

  $ narya prelude.ny -e "notation(0) \"∀\" (x : X) \",\" P ≔ Σ X P"
   ￫ error[E2206]
   ￮ unused notation variable: 'x'
  
  [1]

  $ narya prelude.ny -e "notation(0) \"∀\" (x y : X) \",\" P ≔ Σ X (x ↦ P)"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | notation(0) "∀" (x y : X) "," P ≔ Σ X (x ↦ P)
     ^ parse error: multiple variables not allowed in typed binder
  
  [1]

  $ narya prelude.ny -e "notation(0) \"∀\" (_ : X) \",\" P ≔ Σ X (x ↦ P)"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | notation(0) "∀" (_ : X) "," P ≔ Σ X (x ↦ P)
     ^ parse error: placeholder not allowed in typed binder
  
  [1]

  $ narya prelude.ny -e "notation(0) \"∀\" (x : X X) \",\" P ≔ Σ X (x ↦ P)"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | notation(0) "∀" (x : X X) "," P ≔ Σ X (x ↦ P)
     ^ parse error: type in typed binder must be a variable
  
  [1]

  $ narya prelude.ny -e "notation(0) \"∀\" x \",\" y \",\" P ≔ ex (x y ↦ P)"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument (x y ↦ P) of ex must have a function-type
     with at least 2 arguments, but its type has only 1
  
  [1]

  $ narya prelude.ny -e "notation(0) \"∀\" x \",\" P ≔ Σ (x ↦ P)"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument (x ↦ P) of Σ must have a function-type
     with at least 1 argument, but its type is not a function-type
  
  [1]

  $ narya prelude.ny -e "axiom K : Type" -e "notation(0) \"∀\" Q \",\" x \",\" P ≔ K Q (x ↦ P)"
   ￫ error[E2210]
   ￮ invalid arguments of notation head: K has no argument left for Q
  
  [1]

  $ narya prelude.ny -e "axiom F : Type → Type" -e "notation(0) \"∀\" x \",\" P ≔ F (x ↦ P)"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument (x ↦ P) of F must have a function-type
     with at least 1 argument, but its type is not a function-type
  
  [1]

  $ narya prelude.ny -e "axiom G : (A → A → Type) → Type" -e "notation(0) \"∀\" x \",\" P ≔ G (x ↦ P)" -e "echo ∀ x, (y ↦ Id A x y)" -e "axiom R : A → A → Type" -e "echo G R"
  ∀ x , (y ↦ Id A x y)
    : Type
  
  ∀ x , R x
    : Type
  

  $ narya prelude.ny -e "axiom H : (Fam : Type) → Fam → Type" -e "notation(0) \"∀\" F \",\" x \",\" P ≔ H F (x ↦ P)"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument (x ↦ P) of H must have a function-type
     with at least 1 argument, but its type is not a function-type
  
  [1]

  $ narya prelude.ny -e "def AF : Type ≔ A → Type" -e "axiom J : AF → Type" -e "notation(0) \"∀\" x \",\" P ≔ J (x ↦ P)" -e "echo ∀ x, B x"
  ∀ x , B x
    : Type
  

Modal binders

  $ narya -spatial modal.ny
  (x :♭| A) ⊗ B x
    : Type
  
  A ⊗ C
    : Type
  
  ∃ x , B x
    : Type
  
  ∃ x , B x
    : Type
  
  (x :♭♯| A) ⊠ B x
    : Type
  
  (x :♭♯| A) ⊠ B x
    : Type
  
  (x :♭| A) ⊗ P x
    : Type
  
  ∃ x , P x
    : Type
  
  (x :♭♯| A) ⊠ Q x
    : Type
  

  $ narya -spatial modalprelude.ny -e "echo (x : A) ⊗ B x"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo (x : A) ⊗ B x
     ^ parse error: identity modality doesn't match binding notation's modality ♭
  
  [1]

  $ narya -spatial modalprelude.ny -e "echo (x :♯| A) ⊗ B x"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo (x :♯| A) ⊗ B x
     ^ parse error: modality ♯ doesn't match binding notation's modality ♭
  
  [1]

  $ narya -spatial modalprelude.ny -e "echo ∃ (x : A), B x"
   ￫ error[E1701]
   ￭ command-line exec string
   1 | echo ∃ (x : A), B x
     ^ modality mismatch in checking ascribed lambda (id ≠ ♭)
  
  [1]

  $ narya -spatial modalprelude.ny -e "notation(1) (x : X) \"⊗⊗\" Y ≔ S X (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: typed binder x has no modality,
     but the type of argument (x ↦ Y) of S binds it with modality ♭
  
  [1]

  $ narya -spatial modalprelude.ny -e "notation(1) (x :♯| X) \"⊗⊗\" Y ≔ S X (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: typed binder x has modality ♯,
     but the type of argument (x ↦ Y) of S binds it with modality ♭
  
  [1]

  $ narya -spatial modalprelude.ny -e "notation(1) (x :♭| X) \"⊗⊗\" Y ≔ T X (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: typed binder x has modality ♭,
     but the type of argument (x ↦ Y) of T binds it with modality ♭♯
  
  [1]

  $ narya -spatial modalprelude.ny -e "notation (1) x \"@\" A \"%\" B ≔ S (x ↦ A) B"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument (x ↦ A) of S must have a function-type
     with at least 1 argument, but its type is not a function-type
  
  [1]

Reformatting a notation command

  $ cat >reformat.ny <<'EOS'
  > import "prelude"
  > notation(1) ( x:X ) "×" Y …  ≔  Σ X (  x ↦ {` a comment `} Y )
  > axiom curry : (A → A → A) → A
  > notation(0) "λ²" x "," y "." b ≔ curry ( x y↦b )
  > EOS
  $ narya reformat.ny
   ￫ warning[E2209]
   ￮ replacing printing notation for Σ (previous notation will still be parseable)
  
  $ cat reformat.ny
  import "prelude"
  
  notation(1) (x : X) "×" Y … ≔ Σ X (x ↦ {` a comment `} Y)
  
  axiom curry : (A → A → A) → A
  
  notation(0) "λ²" x "," y "." b ≔ curry (x y ↦ b)

  $ cat >reformat-modal.ny <<'EOS'
  > axiom S : (X :♭| Type) → ((x :♭| X) → Type) → Type
  > notation(1) ( x : ♭ | X ) "⊗" Y … ≔ S X (x ↦ Y)
  > axiom T : (X :♭♯| Type) → ((x :♭♯| X) → Type) → Type
  > notation(1) (x :♭ ♯|X) "⊠" Y … ≔ T X (x ↦ Y)
  > notation(1) (x :♭ {` comment `} ♯|X) "⊠⊠" Y … ≔ T X (x ↦ Y)
  > axiom U : (X :♭ ♯| Type) → (x : ♭ ♯ | X) → Type
  > axiom V : (X :♭
  > ♯| Type) → Type
  > def W (X :♭ {` c1 `} ♯| Type) : Type ≔ let Y :♭ {` c2 `} ♯| Type ≔ X in Type
  > EOS
  $ narya -spatial reformat-modal.ny
   ￫ warning[E2209]
   ￮ replacing printing notation for T (previous notation will still be parseable)
  
  $ cat reformat-modal.ny
  axiom S : (X :♭| Type) → ((x :♭| X) → Type) → Type
  
  notation(1) (x :♭| X) "⊗" Y … ≔ S X (x ↦ Y)
  
  axiom T : (X :♭♯| Type) → ((x :♭♯| X) → Type) → Type
  
  notation(1) (x :♭♯| X) "⊠" Y … ≔ T X (x ↦ Y)
  
  notation(1) (x : ♭ {` comment `} ♯ | X) "⊠⊠" Y … ≔ T X (x ↦ Y)
  
  axiom U : (X :♭♯| Type) → (x :♭♯| X) → Type
  
  axiom V : (X :♭♯| Type) → Type
  
  def W (X : ♭ {` c1 `} ♯ | Type) : Type ≔
    let Y : ♭ {` c2 `} ♯ | Type ≔ X in
    Type

Binding notations whose heads have implicit arguments

  $ narya implicits.ny
  (x : A) ⇛ B x
    : Type
  
  (x : A) ⇛ B x
    : Type
  
  (x : A) ⇛ B x
    : Type
  
  A ⇛ C
    : Type
  
  ∀ x , B x
    : Type
  
  ∀ x , B x
    : Type
  
  (x : A) ⇛ B x
    : Type
  
  All {A} (x ↦ B x)
    : Type
  
  imp x , B x ; c
    : Type
  
  imp x , B x ; c
    : Type
  
  imp x , B x ; c
    : Type
  
  ∀ᵢ x , B x
    : Type
  
  ∀ᵢ x , B x
    : Type
  
  J x , y , Id A x y ; c
    : Type
  
  J x , y , Id A x y ; c
    : Type
  
  ∀ᵢ x , Q {x}
    : Type
  
  𝕂 x , y , F {x} y ; c
    : Type
  
  𝕂 x , y , H a {x} y ; c
    : Type
  
  𝕂 x , y , H a {x} y ; c
    : Type
  

The variables of an abstraction must be bound with the implicitness of the function-type it is given at, and an implicit abstraction must supply an implicit argument.

  $ narya prelude.ny -e "axiom P : ({x : A} → Type) → Type" -e "notation(0) \"℘\" x \",\" Q ≔ P (x ↦ Q)"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument (x ↦ Q) of P must have a function-type
     with at least 1 argument,
     but its type has argument 1 implicit, while the abstraction binds it explicitly
  
  [1]

  $ narya prelude.ny -e "axiom P : (A → {x : A} → Type) → Type" -e "notation(0) \"℘\" x \",\" y \",\" Q ≔ P (x y ↦ Q)"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument (x y ↦ Q) of P must have a function-type
     with at least 2 arguments,
     but its type has argument 2 implicit, while the abstraction binds it explicitly
  
  [1]

  $ narya prelude.ny -e "axiom P : (A → Type) → Type" -e "notation(0) \"℘\" x \",\" Q ≔ P ({x} ↦ Q)"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument ({x} ↦ Q) of P must have a function-type
     with at least 1 argument,
     but its type has argument 1 explicit, while the abstraction binds it implicitly
  
  [1]

  $ narya prelude.ny -e "notation(0) \"℘\" x \",\" Q ≔ ex {x ↦ Q}"
   ￫ error[E2210]
   ￮ invalid arguments of notation head: the next argument of ex is explicit, so it can't be given by the implicit argument {x ↦ Q}
  
  [1]

An abstraction can be reformatted alongside implicit arguments and placeholders.

  $ cat >reformat-implicit.ny <<'EOS'
  > axiom A : Type
  > axiom All : {X : Type} → (X → Type) → Type
  > notation(0) "∀" x "," P … ≔ All {  _  } (  x   ↦   P )
  > axiom J : {F : {x : A} → A → Type} → Type
  > notation(0) "J" x "," y "," P ≔ J {  {  x } y   ↦ P   }
  > echo ∀ (x : A), A
  > EOS
  $ narya reformat-implicit.ny
  ∀ x , A
    : Type
  
  $ cat reformat-implicit.ny
  axiom A : Type
  
  axiom All : {X : Type} → (X → Type) → Type
  
  notation(0) "∀" x "," P … ≔ All {_} (x ↦ P)
  
  axiom J : {F : {x : A} → A → Type} → Type
  
  notation(0) "J" x "," y "," P ≔ J {{x} y ↦ P}
  
  echo ∀ (x : A) , A
