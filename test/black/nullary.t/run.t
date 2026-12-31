  $ narya nullary.ny
  wk A
    : Type⁽ʷ⁾ .
  
  wk A
    : Type⁽ʷ⁾ .
  
  A⁽ʷʷ⁾
    : Type⁽ʷʷ⁾ . .
  
  wk a
    : wk A .
  
  a⁽ʷʷ⁾
    : A⁽ʷʷ⁾ . .
  
  a'
    : wk A .
  
  wk a'
    : A⁽ʷʷ⁾ . .
  
  a'⁽ʷ¹⁾
    : A⁽ʷʷ⁾ . .
  
  a''
    : A⁽ʷʷ⁾ . .
  
  sym a''
    : A⁽ʷʷ⁾ . .
  
  wk a''
    : A⁽ʷʷʷ⁾ . . .
  
  a''⁽ʷ¹⁾
    : A⁽ʷʷʷ⁾ . . .
  
  b
    : B .
  
  wk b
    : B⁽¹ʷ⁾ . .
  
  b⁽ʷ¹⁾
    : B⁽ʷ¹⁾ . .
  
  c
    : C . .
  
  sym c
    : sym C . .
  
  wk c
    : C⁽¹²ʷ⁾ . . .
  
  c⁽ʷ¹⁾
    : C⁽¹ʷ²⁾ . . .
  
  c⁽²¹ʷ⁾
    : C⁽²¹ʷ⁾ . . .
  
  $ narya functions.ny
  (x : wk A) ⇒ wk B x.0
    : Type⁽ʷ⁾ .
  
  (x₀ : wk A .) →⁽ʷ⁾ wk B x₀ .
    : Type
  
  (x : A⁽ʷʷ⁾) ⇒ B⁽ʷʷ⁾ x.00
    : Type⁽ʷʷ⁾ . .
  
  ((x : A⁽ʷʷ⁾) ⇒ B⁽ʷʷ⁾ x.00) .
    : Type⁽ʷ⁾ .
  
  (x₀₀ : A⁽ʷʷ⁾ . .) →⁽ʷʷ⁾ B⁽ʷʷ⁾ x₀₀ . .
    : Type
  
  wk f
    : (x₀ : wk A .) →⁽ʷ⁾ wk B x₀ .
  
  f⁽ʷʷ⁾
    : (x₀₀ : A⁽ʷʷ⁾ . .) →⁽ʷʷ⁾ B⁽ʷʷ⁾ x₀₀ . .
  

  $ narya nominal.ny
  a .subst
    : wk A .
  
  b .subst.1
    : A⁽ʷʷ⁾ . .
  
  sym b .subst.1
    : A⁽ʷʷ⁾ . .
  

In arity 0, every cube of variables has exactly one face, so a higher-dimensional match can use either abstraction.  With a cube abstraction, that face can be referred to with a face suffix.

  $ narya -v match.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 0, modal ≔ trivial
  
   ￫ info[I0001]
   ￮ axiom X assumed
  
   ￫ info[I0000]
   ￮ constant L defined
  
   ￫ info[I0000]
   ￮ constant B defined
  
   ￫ info[I0000]
   ￮ constant cube defined
  
  x ↦ match x [ cons. a y ⤇ y.0 | nil. ⤇ nil. ]
    : (x : L⁽ᵖ⁾ .) → L⁽ᵖ⁾ .
  
   ￫ info[I0000]
   ￮ constant noncube defined
  
  x ↦ match x [ cons. a y ↦ y | nil. ↦ nil. ]
    : (x : L⁽ᵖ⁾ .) → L⁽ᵖ⁾ .
  
   ￫ info[I0000]
   ￮ constant mixed1 defined
  
   ￫ info[I0000]
   ￮ constant mixed2 defined
  
   ￫ info[I0000]
   ￮ constant anon_cube defined
  
  x ↦ match x [ cons. hd y ⤇ y.0 | nil. ⤇ nil. ]
    : (x : L⁽ᵖ⁾ .) → L⁽ᵖ⁾ .
  
   ￫ info[I0000]
   ￮ constant anon_noncube defined
  
  x ↦ match x [ cons. hd y ↦ y | nil. ↦ nil. ]
    : (x : L⁽ᵖ⁾ .) → L⁽ᵖ⁾ .
  
