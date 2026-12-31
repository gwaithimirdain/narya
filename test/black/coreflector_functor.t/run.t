The coreflector functor mode theory has two modes, each with a coreflector named ♭, and a functor ○ between them that commutes with ♭.  Each ♭ is resolved by the mode it is used at.

  $ narya -v cf.ny
   ￫ info[I0100]
   ￮ options set: modal ≔ coreflector functor
  
   ￫ info[I0000]
   ￮ constant εD defined
  
   ￫ info[I0000]
   ￮ constant εC defined
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ○ε defined
  
   ￫ info[I0000]
   ￮ constant ε○ defined
  
   ￫ info[I0000]
   ￮ constant ♭○ defined
  
   ￫ info[I0000]
   ￮ constant ○♭ defined
  
   ￫ info[I0000]
   ￮ constant to defined
  
   ￫ info[I0000]
   ￮ constant fro defined
  
   ￫ info[I0000]
   ￮ constant n1 defined
  
   ￫ info[I0000]
   ￮ constant n2 defined
  
   ￫ info[I0000]
   ￮ constant n3 defined
  
  εD
    : (A :♭| DomType) (x :♭| A) → A
  
  εC
    : (A :♭| CodType) (x :♭| A) → A
  
  n1
    : (A :○♭| DomType) (x :♭♭○♭♭| A) → ○♭ A
  

There is no cell ○ ⇒ ○♭, nor ○ ⇒ ♭○.

  $ narya -e "option modal ≔ coreflector functor" -e "def ○♭ (A :○♭| DomType) : CodType ≔ data [ ○♭. (_ :○♭| A) ]" -e "def bad (A :○| DomType) (x :○| A) : ○♭ A ≔ ○♭. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ○♭ A ≔ ○♭. x
     ^ use of ○ variable behind ○♭ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ○♭ A ≔ ○♭. x
     ^ use of ○ variable behind ○♭ lock requires a key
  
  [1]

  $ narya -e "option modal ≔ coreflector functor" -e "def ♭○ (A :♭○| DomType) : CodType ≔ data [ ♭○. (_ :♭○| A) ]" -e "def bad (A :○| DomType) (x :○| A) : ♭○ A ≔ ♭○. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ♭○ A ≔ ♭○. x
     ^ use of ○ variable behind ♭○ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ♭○ A ≔ ♭○. x
     ^ use of ○ variable behind ♭○ lock requires a key
  
  [1]

The counits and comultiplications at the two modes also share their names, ε and Δ, and are resolved in keys by the mode.  A key can whisker by modalities, each of which is resolved at the mode where the components to its right end.

  $ narya -v keys.ny
   ￫ info[I0100]
   ￮ options set: modal ≔ coreflector functor
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ♭○ defined
  
   ￫ info[I0000]
   ￮ constant ♭D defined
  
   ￫ info[I0000]
   ￮ constant ♭C defined
  
   ￫ info[I0000]
   ￮ constant kD defined
  
   ￫ info[I0000]
   ￮ constant kC defined
  
   ￫ info[I0000]
   ￮ constant dD defined
  
   ￫ info[I0000]
   ￮ constant k1 defined
  
   ￫ info[I0000]
   ￮ constant k2 defined
  

  $ narya -show-unique-keys keys.ny -e "echo kD" -e "echo kC" -e "echo dD" -e "echo k2"
  kD
    : (A :♭♭| DomType) (x :♭♭| A) → ♭D (A #ε.♭)
  
  kC
    : (A :♭♭| CodType) (x :♭♭| A) → ♭C (A #ε.♭)
  
  dD
    : (A :♭| DomType) (x :♭| A) → ♭D (♭D (A #Δ))
  
  k2
    : (A :♭○♭| DomType) (x :♭○♭| A) → ♭○ (A #α.♭ #ε.♭ #α⁻¹)
  

Two modal cells can share a name, even with the same horizontal source, as long as neither of their vertical targets is a suffix of the other, since a key must match the locks at the end of the context.  Here both directions of the isomorphism ♭○ ≅ ○♭ are named α.

  $ narya -v swap.ny
   ￫ info[I0100]
   ￮ options set: modal ≔ coreflector functor (modalcells ≔ ε Δ ε Δ α α)
  
   ￫ info[I0000]
   ￮ constant ○♭ defined
  
   ￫ info[I0000]
   ￮ constant ♭○ defined
  
   ￫ info[I0000]
   ￮ constant to defined
  
   ￫ info[I0000]
   ￮ constant fro defined
  
   ￫ info[I0000]
   ￮ constant to_fro defined
  
   ￫ info[I0000]
   ￮ constant to' defined
  
  $ narya -show-unique-keys swap.ny -e "echo to" -e "echo fro" -e "echo to'"
  to
    : (A :♭○| DomType) (x :♭○| A) → ○♭ (A #α)
  
  fro
    : (A :○♭| DomType) (x :○♭| A) → ♭○ (A #α)
  
  to'
    : (A :♭○| DomType) (x :♭○| A) → ○♭ (A #α)
  

When no meaning of a key matches the locks, all of them are reported.  A composite key is resolved from the right, each part of it having to match the locks already, so the error is reported for the part where none does.

  $ narya -e "option modal ≔ coreflector functor (modalcells ≔ ε Δ ε Δ α α)" -e "def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]" -e "def bad (A :○| DomType) (x :○| A) : ○ A ≔ ○. (x #α)"
   ￫ error[E1707]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ○ A ≔ ○. (x #α)
     ^ none of the vertical targets ○♭, ♭○ of the keys named α matches a suffix of context locks ○
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (modalcells ≔ ε Δ ε Δ α α)" -e "def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]" -e "def bad (A :○| DomType) (x :○| A) : ○ A ≔ ○. (x #♭.α)"
   ￫ error[E1707]
   ￭ command-line exec string
   1 | def bad (A :○| DomType) (x :○| A) : ○ A ≔ ○. (x #♭.α)
     ^ none of the vertical targets ○♭, ♭○ of the keys named α matches a suffix of context locks ○
  
  [1]

But the counit ε : ♭ ⇒ 1 at DomType can't share a name with the comultiplication Δ : ♭ ⇒ ♭♭ there, nor with α : ♭○ ⇒ ○♭, since its vertical target 1 is a suffix of every modality.

  $ narya -e "option modal ≔ coreflector functor (modalcells ≔ ε ε ε Δ α α)"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (modalcells ≔ ε ε ε Δ α α)
     ^ invalid type theory options:
       modal cells named 'ε' have overlapping vertical targets
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (modalcells ≔ ε Δ ε Δ ε α)"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (modalcells ≔ ε Δ ε Δ ε α)
     ^ invalid type theory options:
       modal cells named 'ε' have overlapping vertical targets
  
  [1]

Modalities can share a name if they have different sources and different targets, whether they are named by default or by the user.

  $ narya -e "option modal ≔ coreflector functor (modalities ≔ ♭ ♭ ♭)"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (modalities ≔ ♭ ♭ ♭)
     ^ invalid type theory options:
       modalities named '♭' share a source or target
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (modalities ≔ a b a)"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (modalities ≔ a b a)
     ^ invalid type theory options:
       modalities named 'a' share a source or target
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (modalities ≔ a a ○)" -e "axiom C : DomType" -e "axiom B : CodType" -e "echo (x :a| C) → C" -e "echo (x :a| B) → B"
  (x :a| C) → C
    : DomType
  
  (x :a| B) → B
    : CodType
  

In a left factored coreflection, all three generators have different sources and targets, so □ and △ can have the same name.

  $ narya -v lfcx.ny
   ￫ info[I0100]
   ￮ options set: modal ≔ left factored coreflection (modalities ≔ x x ○)
  
   ￫ info[I0000]
   ￮ constant counit defined
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant counit○ defined
  
   ￫ info[I0000]
   ￮ constant x○x defined
  
   ￫ info[I0000]
   ￮ constant eta defined
  
   ￫ info[I0000]
   ￮ constant eta_inv defined
  
   ￫ info[I0000]
   ￮ constant norm defined
  
   ￫ info[I0000]
   ￮ constant xx○ defined
  
   ￫ info[I0000]
   ￮ constant norm2 defined
  
   ￫ info[I0000]
   ￮ constant x defined
  
   ￫ info[I0000]
   ￮ constant box defined
  
   ￫ info[I0000]
   ￮ constant unbox defined
  
   ￫ info[I0000]
   ￮ constant unbox_box defined
  

When none of the modalities with a name has the mode required, they are all listed.

  $ narya -e "option modal ≔ left factored coreflection (modalities ≔ x x ○)" -e "def f (B : CodType) : CodType ≔ (y :x| B) → B"
   ￫ error[E1717]
   ￭ command-line exec string
   1 | def f (B : CodType) : CodType ≔ (y :x| B) → B
     ^ mode mismatch in synthesizing pi-type (no modality x has target CodType; theirs are Disc, DomType)
  
  [1]

A binding notation declared with an overloaded modality accepts whichever one its head requires, which a source that names them differently can distinguish.

  $ narya nuse.ny
  (x :b| A) ⊗ A
    : CodType
  
  (x :a| C) ⊠ C
    : DomType
  
  (x :○a| C) ⊙ A
    : CodType
  
  (x :b| A) ⊗ F x
    : CodType
  

  $ narya nwrong.ny
   ￫ error[E0200]
   ￭ $TESTCASE_ROOT/nwrong.ny
   7 | echo (x :a| A) ⊗ A
     ^ parse error: modality a doesn't match binding notation's modality b
  
  [1]

A notation for a constructor, which allows any modality, is not affected by the names of modalities.

  $ narya nconstruse.ny
  (x :b| A) ⊘ d
    : WC
  
  (x :a| C) ⊘ c
    : WD
  

  $ narya nconstrwrong.ny
   ￫ error[E1700]
   ￭ $TESTCASE_ROOT/nconstrwrong.ny
   17 | echo ((x :a| A) ⊘ d : WC)
      ^ mode mismatch in checking ascribed lambda (DomType (target of a) ≠ CodType)
  
  [1]

  $ narya nprelude.ny -e "notation(1) (x :○○| X) \"⊚\" Y … ≔ U X (x ↦ Y)"
   ￫ error[E1719]
   ￭ command-line exec string
   1 | notation(1) (x :○○| X) "⊚" Y … ≔ U X (x ↦ Y)
     ^ generators of modality ○○ don't compose
  
  [1]

A transparency given for an overloaded name applies to all the modalities with that name.

  $ narya -e "option modal ≔ coreflector functor (transparent ♭ ≔ nonrecursive)" -e "def BD : DomType ≔ data [ t. | f. ]" -e "def gD (x :♭| BD) : BD ≔ match x [ t. ↦ t. | f. ↦ f. ]" -e "def BC : CodType ≔ data [ t. | f. ]" -e "def gC (x :♭| BC) : BC ≔ match x [ t. ↦ t. | f. ↦ f. ]" -e "echo gC"
  gC
    : (x :♭| BC) → BC
  

  $ narya -e "option modal ≔ coreflector functor (modalities ≔ a b ○, transparent a ≔ nonrecursive)" -e "def BD : DomType ≔ data [ t. | f. ]" -e "def gD (x :a| BD) : BD ≔ match x [ t. ↦ t. | f. ↦ f. ]" -e "def BC : CodType ≔ data [ t. | f. ]" -e "def gC (x :b| BC) : BC ≔ match x [ t. ↦ t. | f. ↦ f. ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def gC (x :b| BC) : BC ≔ match x [ t. ↦ t. | f. ↦ f. ]
     ^ window modality b has transparency 'singleton', but a datatype with zero or multiple constructors requires at least 'nonrecursive'
  
  [1]

So a source that gives a transparency to an overloaded name agrees with one that gives it to each of the modalities separately, but not to only one of them.

  $ narya transparent2.ny

  $ narya transparent3.ny
   ￫ error[E2321]
   ￭ $TESTCASE_ROOT/transparent.ny
   1 | option modal ≔ coreflector functor (transparent ♭ ≔ any)
     ^ conflicting type theory options between file 'transparent.ny' and the options already in force:
       modality transparencies ((♭ : CodType → CodType)=any,(♭ : DomType → DomType)=any vs. (♭ : DomType → DomType)=any)
  
  [1]

A transparency can be given for only one of the modalities with an overloaded name, by qualifying it with its source and target.

  $ narya -v -e "option modal ≔ coreflector functor (transparent (♭ : DomType → DomType) ≔ nonrecursive)" -e "def BD : DomType ≔ data [ t. | f. ]" -e "def gD (x :♭| BD) : BD ≔ match x [ t. ↦ t. | f. ↦ f. ]" -e "def BC : CodType ≔ data [ t. | f. ]" -e "def gC (x :♭| BC) : BC ≔ match x [ t. ↦ t. | f. ↦ f. ]"
   ￫ info[I0100]
   ￮ options set: modal ≔ coreflector functor (transparent (♭ : DomType → DomType) ≔ nonrecursive)
  
   ￫ info[I0000]
   ￮ constant BD defined
  
   ￫ info[I0000]
   ￮ constant gD defined
  
   ￫ info[I0000]
   ￮ constant BC defined
  
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def gC (x :♭| BC) : BC ≔ match x [ t. ↦ t. | f. ↦ f. ]
     ^ window modality ♭ has transparency 'singleton', but a datatype with zero or multiple constructors requires at least 'nonrecursive'
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (transparent (♭ : CodType -> CodType) := nonrecursive)" -e "def BC : CodType ≔ data [ t. | f. ]" -e "def gC (x :♭| BC) : BC ≔ match x [ t. ↦ t. | f. ↦ f. ]" -e "def BD : DomType ≔ data [ t. | f. ]" -e "def gD (x :♭| BD) : BD ≔ match x [ t. ↦ t. | f. ↦ f. ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def gD (x :♭| BD) : BD ≔ match x [ t. ↦ t. | f. ↦ f. ]
     ^ window modality ♭ has transparency 'singleton', but a datatype with zero or multiple constructors requires at least 'nonrecursive'
  
  [1]

Each of them can be given a different one.

  $ narya -v -e "option modal ≔ coreflector functor (transparent (♭ : DomType → DomType) ≔ nonrecursive, transparent (♭ : CodType → CodType) ≔ any)"
   ￫ info[I0100]
   ￮ options set: modal ≔ coreflector functor (transparent (♭ : CodType → CodType) ≔ any, transparent (♭ : DomType → DomType) ≔ nonrecursive)
  

A name that isn't overloaded can also be qualified.  The modes, like the modality, are called by the names that the source gives them.

  $ narya -e "option modal ≔ coreflector functor (modes ≔ D C, transparent (○ : D → C) ≔ nonrecursive)" -e "def B : D ≔ data [ t. | f. ]" -e "def BC : C ≔ data [ t. | f. ]" -e "def g (x :○| B) : BC ≔ match x [ t. ↦ t. | f. ↦ f. ]" -e "echo g"
  g
    : (x :○| B) → BC
  

  $ narya qualified.ny

  $ narya qualified.ny

  $ narya transparent.ny qualified.ny
   ￫ error[E2321]
   ￭ $TESTCASE_ROOT/qualified.ny
   1 | option modal ≔ coreflector functor (transparent (♭ : DomType → DomType) ≔ any)
     ^ conflicting type theory options between file 'qualified.ny' and the options already in force:
       modality transparencies ((♭ : DomType → DomType)=any vs. (♭ : CodType → CodType)=any,(♭ : DomType → DomType)=any)
  
  [1]

There must be a modality with that name, source, and target.

  $ narya -e "option modal ≔ coreflector functor (transparent (♭ : DomType → CodType) ≔ any)" -e "axiom A : DomType"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (transparent (♭ : DomType → CodType) ≔ any)
     ^ invalid type theory options:
       no generating modality named '♭' from DomType to CodType, so it has no transparency
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (modes ≔ D C, transparent (♭ : DomType → DomType) ≔ any)" -e "axiom A : D"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (modes ≔ D C, transparent (♭ : DomType → DomType) ≔ any)
     ^ invalid type theory options:
       no generating modality named '♭' from DomType to DomType, so it has no transparency
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (transparent (♯ : DomType → DomType) ≔ any)" -e "axiom A : DomType"
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (transparent (♯ : DomType → DomType) ≔ any)
     ^ invalid type theory options:
       no generating modality named '♯', so it has no transparency
  
  [1]

No modality can be given two transparencies.

  $ narya -e "option modal ≔ coreflector functor (transparent (♭ : DomType → DomType) ≔ any, transparent (♭ : DomType → DomType) ≔ none)"
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (transparent (♭ : DomType → DomType) ≔ any, transparent (♭ : DomType → DomType) ≔ none)
     ^ invalid 'option modal':
       duplicate transparency for modality '(♭ : DomType → DomType)'
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (transparent ♭ ≔ any, transparent (♭ : DomType → DomType) ≔ none)"
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (transparent ♭ ≔ any, transparent (♭ : DomType → DomType) ≔ none)
     ^ invalid 'option modal':
       duplicate transparency for modality '(♭ : DomType → DomType)'
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (transparent (♭ : DomType → DomType) ≔ none, transparent ♭ ≔ any)"
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (transparent (♭ : DomType → DomType) ≔ none, transparent ♭ ≔ any)
     ^ invalid 'option modal': duplicate transparency for modality '♭'
  
  [1]

Only a "transparent" clause can have a qualified modality, and only one, in place of an unqualified one.

  $ narya -e "option modal ≔ coreflector functor (modalities (♭ : DomType → DomType) ≔ a)"
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (modalities (♭ : DomType → DomType) ≔ a)
     ^ invalid 'option modal':
       unknown clause 'modalities (♭ : DomType → DomType)'
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (transparent ♭ (♭ : DomType → DomType) ≔ any)"
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (transparent ♭ (♭ : DomType → DomType) ≔ any)
     ^ invalid 'option modal':
       unknown clause 'transparent ♭ (♭ : DomType → DomType)'
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (transparent (♭ : DomType → DomType))"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (transparent (♭ : DomType → DomType))
     ^ parse error: invalid syntax
  
  [1]

  $ narya -e "option modal ≔ coreflector functor (transparent (♭ : DomType) ≔ any)"
   ￫ error[E0200]
   ￭ command-line exec string
   1 | option modal ≔ coreflector functor (transparent (♭ : DomType) ≔ any)
     ^ parse error: invalid syntax
  
  [1]

Reformatting preserves comments in a qualified modality.

  $ cat qualcomments.ny > qualcomments2.ny

  $ narya qualcomments2.ny

  $ cat qualcomments2.ny
  option modal ≔ coreflector functor (transparent {` a `} ( {` b `} ♭ {` c `} : {` d `} DomType {` e `} → {` f `} DomType {` g `} ) {` h `} ≔ {` i `} any {` j `} , transparent ` line 1
    ( ` line 2
    ♭ ` line 3
    : ` line 4
    CodType ` line 5
    → ` line 6
    CodType ` line 7
    ) ` line 8
    ≔ singleton)
  
  axiom X : DomType

  $ cp qualcomments2.ny qualcomments3.ny

  $ narya qualcomments3.ny

  $ diff qualcomments2.ny qualcomments3.ny
