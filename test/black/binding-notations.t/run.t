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
   ￫ error[E2211]
   ￮ invalid binding in notation: K doesn't take enough arguments for this notation
  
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

  $ narya modal.ny
  (x :♭| A) ⊗ B x
    : Type
  
  (𝑥 :♭| A) ⊗ C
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
  

  $ narya modalprelude.ny -e "echo (x : A) ⊗ B x"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo (x : A) ⊗ B x
     ^ parse error: identity modality doesn't match binding notation's modality ♭
  
  [1]

  $ narya modalprelude.ny -e "echo (x :♯| A) ⊗ B x"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo (x :♯| A) ⊗ B x
     ^ parse error: modality ♯ doesn't match binding notation's modality ♭
  
  [1]

  $ narya modalprelude.ny -e "echo ∃ (x : A), B x"
   ￫ error[E1701]
   ￭ command-line exec string
   1 | echo ∃ (x : A), B x
     ^ modality mismatch in checking ascribed lambda (id ≠ ♭)
  
  [1]

  $ narya modalprelude.ny -e "notation(1) (x : X) \"⊗⊗\" Y ≔ S X (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: typed binder x has no modality,
     but the type of argument (x ↦ Y) of S binds it with modality ♭
  
  [1]

  $ narya modalprelude.ny -e "notation(1) (x :♯| X) \"⊗⊗\" Y ≔ S X (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: typed binder x has modality ♯,
     but the type of argument (x ↦ Y) of S binds it with modality ♭
  
  [1]

  $ narya modalprelude.ny -e "notation(1) (x :♭| X) \"⊗⊗\" Y ≔ T X (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: typed binder x has modality ♭,
     but the type of argument (x ↦ Y) of T binds it with modality ♭♯
  
  [1]

  $ narya modalprelude.ny -e "notation (1) x \"@\" A \"%\" B ≔ S (x ↦ A) B"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument (x ↦ A) of S must have a function-type
     with at least 1 argument, but its type is not a function-type
  
  [1]

A bare type at a typed binder means an anonymous variable with identity modality, so it isn't allowed if the modality is something else.

  $ narya modalprelude.ny -e "echo A ⊗ C"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo A ⊗ C
     ^ parse error: identity modality doesn't match binding notation's modality ♭
  
  [1]

A placeholder modality with a constant head becomes the modality in its type.

  $ narya modalprelude.ny -e "notation(1) (x :_| X) \"⊗⊗\" Y ≔ S X (x ↦ Y)" -e "echo (x :♭| A) ⊗⊗ B x"
   ￫ warning[E2209]
   ￮ replacing printing notation for S (previous notation will still be parseable)
  
  (x :♭| A) ⊗⊗ B x
    : Type
  

  $ narya modalprelude.ny -e "notation(1) (x :_| X) \"⊗⊗\" Y ≔ S X (x ↦ Y)" -e "echo (x :♯| A) ⊗⊗ B x"
   ￫ warning[E2209]
   ￮ replacing printing notation for S (previous notation will still be parseable)
  
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo (x :♯| A) ⊗⊗ B x
     ^ parse error: modality ♯ doesn't match binding notation's modality ♭
  
  [1]

A constructor doesn't determine a modality, so its notations can only require the identity modality or allow any.

  $ narya modalconstruse.ny
  (x : A) ⊗ f x
    : Plain
  
  A ⊗ c
    : Plain
  
  (x :♯| A) ⊗ g x
    : Sharp
  
  (𝑥 :♯| A) ⊗ c
    : Sharp
  
  (x : A) × f x
    : Plain
  
  A × c
    : Plain
  
  pair. A (x ↦ g x)
    : Sharp
  
  pair. A (𝑥 ↦ c)
    : Sharp
  

  $ narya modalconstr.ny -e "notation(1) (x :♯| X) \"⊗⊗\" Y ≔ sup. X (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: typed binder x can't have a specific modality ♯,
     since that isn't determined by the head sup;
     use a placeholder (x :_| …) to allow any modality
  
  [1]

The modality written is checked against the type of the constructor.

  $ narya modalconstr.ny -e "echo ((x :♭| A) ⊗ c : Sharp)"
   ￫ error[E1701]
   ￭ command-line exec string
   1 | echo ((x :♭| A) ⊗ c : Sharp)
     ^ modality mismatch in checking ascribed lambda (♭ ≠ ♯)
  
  [1]

  $ narya modalconstr.ny -e "echo (A ⊗ c : Sharp)"
   ￫ error[E1701]
   ￭ command-line exec string
   1 | echo (A ⊗ c : Sharp)
     ^ modality mismatch in checking ascribed lambda (id ≠ ♯)
  
  [1]

  $ narya modalconstr.ny -e "echo ((x :♯| A) ⊗ c : Plain)"
   ￫ error[E1701]
   ￭ command-line exec string
   1 | echo ((x :♯| A) ⊗ c : Plain)
     ^ modality mismatch in checking ascribed lambda (♯ ≠ id)
  
  [1]

  $ narya modalconstr.ny -e "echo ((x : A) × c : Sharp)"
   ￫ error[E1701]
   ￭ command-line exec string
   1 | echo ((x : A) × c : Sharp)
     ^ modality mismatch in checking ascribed lambda (id ≠ ♯)
  
  [1]

  $ narya modalconstr.ny -e "echo ((x :♯| A) × c : Sharp)"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo ((x :♯| A) × c : Sharp)
     ^ parse error: modality ♯ doesn't match binding notation's identity modality
  
  [1]

Placeholder modalities are only for notations.

  $ narya modalconstr.ny -e "axiom h : (x :_| A) → C"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | axiom h : (x :_| A) → C
     ^ parse error: invalid modality
  
  [1]

A constant or its argument can have a type that is a higher-dimensional function-type, but whose arguments are nevertheless zero-dimensional because their modalities are discrete.

  $ narya higherhead.ny -e "notation(1) (x :♭| X) \"⊗\" Y ≔ H X (x ↦ Y)"

  $ narya higherhead.ny -e "notation(1) (x :_| X) \"⊗\" Y ≔ H X (x ↦ Y)" -e "echo (x :♭| A) ⊗ B x" -e "echo H A B" -e "echo (x : A) ⊗ C"
  (x :♭| A) ⊗ B x
    : Br C (h A (x ↦ B x)) (h A (x ↦ B x))
  
  (x :♭| A) ⊗ B x
    : Br C (h A B) (h A B)
  
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo (x : A) ⊗ C
     ^ parse error: identity modality doesn't match binding notation's modality ♭
  
  [1]

  $ narya higherhead.ny -e "notation(1) (x : X) \"⊗\" Y ≔ H X (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: typed binder x has no modality,
     but the type of argument (x ↦ Y) of H binds it with modality ♭
  
  [1]

  $ narya higherhead.ny -e "notation(0) \"λλ\" x \",\" Y ≔ I (x ↦ Y)" -e "echo λλ x, rel g x" -e "echo I (rel g)"
  λλ x , rel g x
    : Type
  
  λλ x , rel g x
    : Type
  

We can also look past an argument that really is higher-dimensional, whose boundary is inferred.

  $ narya higherhead.ny -e "notation(0) \"KK\" Z \",\" (x :♭| X) \",\" Y ≔ K Z X (x ↦ Y)"

  $ narya higherhead.ny -e "notation(0) \"KK\" Z \",\" (x :_| X) \",\" Y ≔ K Z X (x ↦ Y)" -e "echo KK D, (x :♭| A), B x" -e "echo K D A B"
  KK D , (x :♭| A) , B x
    : Br C (k A A (x ↦ B x)) (k A A (x ↦ B x))
  
  KK D , (x :♭| A) , B x
    : Br C (k A A B) (k A A B)
  

  $ narya higherhead.ny -e "notation(0) \"KK\" Z \",\" (x : X) \",\" Y ≔ K Z X (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: typed binder x has no modality,
     but the type of argument (x ↦ Y) of K binds it with modality ♭
  
  [1]

But an abstraction can't be such an argument, since its boundary can't be inferred.

  $ narya higherhead.ny -e "notation(0) \"LL\" x \",\" Y ≔ L (x ↦ Y)"
   ￫ error[E2211]
   ￮ invalid binding in notation: argument (x ↦ Y) of L can't be an abstraction,
     since it is higher-dimensional and its boundary can't be inferred
  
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
  > option modal ≔ spatial
  > axiom S : (X :♭| Type) → ((x :♭| X) → Type) → Type
  > notation(1) ( x : ♭ | X ) "⊗" Y … ≔ S X (x ↦ Y)
  > axiom T : (X :♭♯| Type) → ((x :♭♯| X) → Type) → Type
  > notation(1) (x :♭ ♯|X) "⊠" Y … ≔ T X (x ↦ Y)
  > notation(1) (x :♭ {` comment `} ♯|X) "⊠⊠" Y … ≔ T X (x ↦ Y)
  > notation(1) (x : _ | X) "⊡" Y … ≔ node. X (x ↦ Y)
  > notation(1) (x : {` c1 `} _ {` c2 `} | {` c3 `} X) "⊞" Y … ≔ leaf. X (x ↦ Y)
  > axiom U : (X :♭ ♯| Type) → (x : ♭ ♯ | X) → Type
  > axiom V : (X :♭
  > ♯| Type) → Type
  > def W (X :♭ {` c1 `} ♯| Type) : Type ≔ let Y :♭ {` c2 `} ♯| Type ≔ X in Type
  > EOS
  $ narya reformat-modal.ny
   ￫ warning[E2209]
   ￮ replacing printing notation for T (previous notation will still be parseable)
  
  $ cat reformat-modal.ny
  option modal ≔ spatial
  
  axiom S : (X :♭| Type) → ((x :♭| X) → Type) → Type
  
  notation(1) (x :♭| X) "⊗" Y … ≔ S X (x ↦ Y)
  
  axiom T : (X :♭♯| Type) → ((x :♭♯| X) → Type) → Type
  
  notation(1) (x :♭♯| X) "⊠" Y … ≔ T X (x ↦ Y)
  
  notation(1) (x : ♭ {` comment `} ♯ | X) "⊠⊠" Y … ≔ T X (x ↦ Y)
  
  notation(1) (x :_| X) "⊡" Y … ≔ node. X (x ↦ Y)
  
  notation(1) (x : {` c1 `} _ {` c2 `} | {` c3 `} X) "⊞" Y …
    ≔ leaf. X (x ↦ Y)
  
  axiom U : (X :♭♯| Type) → (x :♭♯| X) → Type
  
  axiom V : (X :♭♯| Type) → Type
  
  def W (X : ♭ {` c1 `} ♯ | Type) : Type ≔
    let Y : ♭ {` c2 `} ♯ | Type ≔ X in
    Type

  $ cp reformat-modal.ny reformatted.ny

  $ narya reformat-modal.ny
   ￫ warning[E2209]
   ￮ replacing printing notation for T (previous notation will still be parseable)
  
  $ diff reformatted.ny reformat-modal.ny
