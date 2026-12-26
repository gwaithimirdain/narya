  $ narya -v holes.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
  B
    : Type
  
   ￫ info[I0000]
   ￮ constant id defined
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom g assumed
  
   ￫ info[I0000]
   ￮ constant f defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     A → B
  
   ￫ info[I0001]
   ￮ axiom a_very_long_variable assumed
  
   ￫ info[I0001]
   ￮ axiom a_very_long_function assumed
  
   ￫ info[I0000]
   ￮ constant f' defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     ----------------------------------------------------------------------
     A → B
  
   ￫ info[I0007]
   ￮ section sec opened
  
   ￫ info[I0002]
   ￮ notation «&» defined
  
   ￫ info[I0000]
   ￮ constant f' defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?2:
     
     ----------------------------------------------------------------------
     A → B
  
   ￫ info[I0008]
   ￮ section sec closed
  
   ￫ info[I0002]
   ￮ notation «$» defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant plus defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?3:
     
     m : ℕ
     n ≔ 0 : ℕ
     ----------------------------------------------------------------------
     ℕ
  
   ￫ info[I3003]
   ￮ hole ?4:
     
     m : ℕ
     n : ℕ
     n′ ≔ suc. n : ℕ (not in scope)
     ----------------------------------------------------------------------
     ℕ
  
   ￫ info[I0001]
   ￮ axiom P assumed
  
   ￫ info[I0000]
   ￮ constant anop defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?5:
     
     n″ : ℕ (not in scope)
     n′ : ℕ
     n : ℕ
     ----------------------------------------------------------------------
     P n
  
   ￫ info[I0000]
   ￮ constant anop' defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?6:
     
     n′ : ℕ
     n″ : ℕ (not in scope)
     n : ℕ
     ----------------------------------------------------------------------
     P n
  
   ￫ info[I0000]
   ￮ constant anop'' defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?7:
     
     n′ : ℕ (not in scope)
     𝑥 : ℕ (not in scope)
     n : ℕ
     ----------------------------------------------------------------------
     P n
  
   ￫ info[I0000]
   ￮ constant anop''' defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?8:
     
     𝑥 : ℕ
     𝑦 : ℕ (not in scope)
     n : ℕ
     ----------------------------------------------------------------------
     P n
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant pp defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?9:
     
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I3003]
   ￮ hole ?10:
     
     ----------------------------------------------------------------------
     pp .fst
  
   ￫ info[I0000]
   ￮ constant pp' defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?11:
     
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I3003]
   ￮ hole ?12:
     
     ----------------------------------------------------------------------
     ?11
  
   ￫ info[I0000]
   ￮ constant foo defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?13:
     
     bar : ℕ
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I0000]
   ￮ constant foo' defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?14:
     
     bar : Type
     x : bar
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I0000]
   ￮ constant gel0 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?15:
     
     A : Type
     B : Type
     x.0 : A
     x.1 : B
     x.2 : gel0 A B x.0 x.1
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I0000]
   ￮ constant gel1 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?16:
     
     A : Type
     B : Type
     x.0 : A
     x.1 : B
     x.2 : gel1 A B x.0 x.1
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I0000]
   ￮ constant gel2 defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?17:
     
     A : Type
     B : Type
     x.0 : A
     x.1 : B
     x.2 : gel2 A B x.0 x.1
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I3003]
   ￮ hole ?18:
     
     A : Type
     B : Type
     x.0 : A
     x.1 : B
     x.2 : gel2 A B x.0 x.1
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I0000]
   ￮ constant gel3 defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?19:
     
     A : Type
     B : Type
     x.0 : A
     x.1 : B
     x.2 : gel3 A B x.0 x.1
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I3003]
   ￮ hole ?20:
     
     A : Type
     B : Type
     x.0 : A
     x.1 : B
     x.2 : gel3 A B x.0 x.1
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I0001]
   ￮ axiom C assumed
  
   ￫ info[I0000]
   ￮ constant AC defined
  
   ￫ info[I0000]
   ￮ constant ac defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?21:
     
     ----------------------------------------------------------------------
     ℕ → A
  
   ￫ info[I3003]
   ￮ hole ?22:
     
     ----------------------------------------------------------------------
     C (ac .a 0)
  
   ￫ info[I0000]
   ￮ constant ida defined
  
   ￫ info[I0000]
   ￮ constant ideqid defined
  
  {u} {u′} u″ ↦ u″
    : {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Br A 𝑥₀ 𝑥₁) →⁽ᵖ⁾ Br A 𝑥₀ 𝑥₁
  
   ￫ info[I0000]
   ￮ constant ideqid' defined
  
  {u} {u′} u′′ ↦ u′′
    : {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Br A 𝑥₀ 𝑥₁) →⁽ᵖ⁾ Br A 𝑥₀ 𝑥₁
  
   ￫ info[I0000]
   ￮ constant ideqid'' defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?23:
     
     u″ : A (not in scope)
     u′ : A (not in scope)
     u : Br A u″ u′
     ----------------------------------------------------------------------
     Br A u″ u′
  
   ￫ info[I0000]
   ￮ constant afam defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?24:
     
     X : Type
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I0000]
   ￮ constant idafam defined
  
   ￫ info[I0001]
   ￮ axiom f0 assumed
  
   ￫ info[I0000]
   ￮ constant f2 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?25:
     
     x.0 : A
     x.1 : A
     x.2 : Br A x.0 x.1
     ----------------------------------------------------------------------
     Br B (f0 x.0) (f0 x.1)
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant p defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?26:
     
     ----------------------------------------------------------------------
     prod
  
   ￫ info[I0001]
   ￮ axiom p0 assumed
  
   ￫ info[I0000]
   ￮ constant p2 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?27:
     
     ----------------------------------------------------------------------
     prod⁽ᵖ⁾ p0 p0
  
   ￫ info[I0000]
   ￮ constant prod' defined
  
   ￫ warning[E2100]
   ￭ $TESTCASE_ROOT/holes.ny
   110 | def p : prod ≔ ?
       ^ previous definition
   116 | def p : prod' ≔ ?
       ^ redefining constant: p
  
   ￫ info[I0000]
   ￮ constant p defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?28:
     
     ----------------------------------------------------------------------
     prod'
  
   ￫ error[E3002]
   ￮ file holes.ny contains open holes
  
  [1]

  $ narya -v dtt-holes.ny
   ￫ info[I0100]
   ￮ options set: parametric d ≔ 1 (external), modal ≔ tconn (discrete ≔ d)
  
   ￫ info[I0000]
   ￮ constant f defined
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/dtt-holes.ny
   6 | def g (X : Type) : Type⁽ᵈ⁾ X ≔ (f ?)⁽ᵈ⁾
     ^ term synthesized type
         Type⁽ᵈ⁾ ?0
       but is being checked against type
         Type⁽ᵈ⁾ X
       unequal head terms:
         ?0
       does not equal
         X
  
  [1]

Holes in echo:

  $ narya -e 'echo (? : Type)'
  ?0
    : Type
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

No holes in imported file

  $ echo 'def A : Type := ?' >to_import.ny

  $ narya -e 'import "to_import"'
   ￫ error[E2002]
   ￭ $TESTCASE_ROOT/to_import.ny
   1 | def A : Type := ?
     ^ imported file '$TESTCASE_ROOT/to_import.ny' cannot contain holes
  
  [1]

A case tree construct in a kinetic position is wrapped in a metavariable, which is displayed as its definition (here appearing in the types of holes).

  $ narya -v -fake-interact 'def B : Type ≔ data [ true. | false. ]  def J (A : Type) (a : A) : A → Type ≔ data [ rfl. : J A a a ]
  > def t1 (b : B) : B ≔ ((p ↦ true.) : J Type (match b [ true. ↦ B | false. ↦ Type ]) B → B) ?
  > def t2 (b : B) : B ≔ ((p ↦ true.) : J (B → B) [ true. ↦ b | false. ↦ true. ] (x ↦ x) → B) ?
  > def t3 (X : Type) : B ≔ ((p ↦ true.) : J Type (sig (x : X, y : B)) X → B) ?
  > def t4 (X : Type) : B ≔ ((p ↦ true.) : J Type (data [ a. | b. (_ : X) ]) X → B) ?
  > def t5 (X : Type) : B ≔ ((p ↦ true.) : J Type (codata [ x .head : X | x .tail : ? ]) X → B) ?'
   ￫ info[I0000]
   ￮ constant B defined
  
   ￫ info[I0000]
   ￮ constant J defined
  
   ￫ hint[H0403]
   ￭ command line fake-interact
   2 | def t1 (b : B) : B ≔ ((p ↦ true.) : J Type (match b [ true. ↦ B | false. ↦ Type ]) B → B) ?
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant t1 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     b : B
     ----------------------------------------------------------------------
     J Type (match #(gen) b [ false. ↦ Type | true. ↦ B ]) B
  
   ￫ hint[H0403]
   ￭ command line fake-interact
   3 | def t2 (b : B) : B ≔ ((p ↦ true.) : J (B → B) [ true. ↦ b | false. ↦ true. ] (x ↦ x) → B) ?
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant t2 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     b : B
     ----------------------------------------------------------------------
     J (B → B) (𝑥 ↦ match #(gen) 𝑥 [ false. ↦ true. | true. ↦ b ]) (x ↦ x)
  
   ￫ hint[H0403]
   ￭ command line fake-interact
   4 | def t3 (X : Type) : B ≔ ((p ↦ true.) : J Type (sig (x : X, y : B)) X → B) ?
     ^ sig encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant t3 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?2:
     
     X : Type
     ----------------------------------------------------------------------
     J Type (sig #(gen) ( x : X, y : B )) X
  
   ￫ hint[H0403]
   ￭ command line fake-interact
   5 | def t4 (X : Type) : B ≔ ((p ↦ true.) : J Type (data [ a. | b. (_ : X) ]) X → B) ?
     ^ data encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant t4 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?3:
     
     X : Type
     ----------------------------------------------------------------------
     J Type (data #(gen) [ a. | b. (𝑥 : X) ]) X
  
   ￫ hint[H0403]
   ￭ command line fake-interact
   6 | def t5 (X : Type) : B ≔ ((p ↦ true.) : J Type (codata [ x .head : X | x .tail : ? ]) X → B) ?
     ^ codata encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant t5 defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?4:
     
     X : Type
     x : codata #(gen) [ x′ .head : X | x′ .tail : ?4 ]
     ----------------------------------------------------------------------
     Type
  
   ￫ info[I3003]
   ￮ hole ?5:
     
     X : Type
     ----------------------------------------------------------------------
     J Type (codata #(gen) [ x .head : X | x .tail : ?4 ]) X
  

If such a metavariable has a nontrivial environment, its definition is wrapped in a let-only binding the variables of its context, which by default displays only their names.

  $ narya -v -fake-interact 'def B : Type ≔ data [ true. | false. ]  def J (A : Type) (a : A) : A → Type ≔ data [ rfl. : J A a a ]
  > def t (b : B) : B ≔ ((y p ↦ true.) : (y : B) → J Type (match y [ true. ↦ B | false. ↦ Type ]) B → B) b ?
  > axiom u : B
  > def f (x : B) : Type ≔ J Type (match x [ true. ↦ B | false. ↦ Type ]) B
  > echo f u
  > echo refl f (refl u)'
   ￫ info[I0000]
   ￮ constant B defined
  
   ￫ info[I0000]
   ￮ constant J defined
  
   ￫ hint[H0403]
   ￭ command line fake-interact
   2 | def t (b : B) : B ≔ ((y p ↦ true.) : (y : B) → J Type (match y [ true. ↦ B | false. ↦ Type ]) B → B) b ?
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant t defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     b : B
     ----------------------------------------------------------------------
     J Type
       (let only b, y ≔ ⋯ in (match #(gen) y [ false. ↦ Type | true. ↦ B ] : Type))
       B
  
   ￫ info[I0001]
   ￮ axiom u assumed
  
   ￫ hint[H0403]
   ￭ command line fake-interact
   4 | def f (x : B) : Type ≔ J Type (match x [ true. ↦ B | false. ↦ Type ]) B
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant f defined
  
  J Type
    (let only x ≔ ⋯ in (match #(gen) x [ false. ↦ Type | true. ↦ B ] : Type))
    B
    : Type
  
  J⁽ᵉ⁾ Type⁽ᵉ⁾
    (let⁽ᵉ⁾ only x ≔ ⋯ in
     (match #(gen) x [ false. ↦ Type | true. ↦ B ] : Type)) B⁽ᵉ⁾
    : Type⁽ᵉ⁾
        (J Type
           (let only x ≔ ⋯ in
            (match #(gen) x [ false. ↦ Type | true. ↦ B ] : Type)) B)
        (J Type
           (let only x ≔ ⋯ in
            (match #(gen) x [ false. ↦ Type | true. ↦ B ] : Type)) B)
  

Reformatting preserves the contents of holes, including nested ones.

  $ cat >reformat_holes.ny <<'EOT'
  > axiom   A : Type
  > def B : Type ≔   ?
  > def C : Type ≔ ¿ʔ
  > def D : Type ≔   ¿ fill this with A ʔ
  > def E : Type ≔ ¿outer ¿inner ʔ outerʔ
  > EOT

  $ narya reformat_holes.ny >/dev/null 2>&1
  [1]

  $ cat reformat_holes.ny
  axiom A : Type
  
  def B : Type ≔ ?
  
  def C : Type ≔ ¿ʔ
  
  def D : Type ≔ ¿ fill this with A ʔ
  
  def E : Type ≔ ¿outer ¿inner ʔ outerʔ

If a let-bound variable's definition and type don't fit on one line, the type goes on its own line.

  $ narya -v -fake-interact 'axiom A : Type
  > axiom f : A → A → A → A
  > axiom aaaaaaaaaaaaaaaaaaaa : A
  > def t : A ≔ let x ≔ f (f aaaaaaaaaaaaaaaaaaaa aaaaaaaaaaaaaaaaaaaa aaaaaaaaaaaaaaaaaaaa) (f aaaaaaaaaaaaaaaaaaaa aaaaaaaaaaaaaaaaaaaa aaaaaaaaaaaaaaaaaaaa) aaaaaaaaaaaaaaaaaaaa in ?'
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0001]
   ￮ axiom aaaaaaaaaaaaaaaaaaaa assumed
  
   ￫ info[I0000]
   ￮ constant t defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     x ≔ f (f aaaaaaaaaaaaaaaaaaaa aaaaaaaaaaaaaaaaaaaa aaaaaaaaaaaaaaaaaaaa)
           (f aaaaaaaaaaaaaaaaaaaa aaaaaaaaaaaaaaaaaaaa aaaaaaaaaaaaaaaaaaaa)
           aaaaaaaaaaaaaaaaaaaa
       : A
     ----------------------------------------------------------------------
     A
  

Commands that refer to a hole by number are only allowed in interactive mode, whether or not the hole exists.

  $ for c in 'solve 0 ≔ Type' 'split 0 ≔ _' 'show hole 0' 'echo in 0 Type' 'synth in 0 Type' 'about in 0 Type' 'solve 7 ≔ Type'; do narya -e "def x : Type ≔ ? $c"; done
   ￫ error[E2001]
   ￮ command 'solve' only allowed in interactive mode
  
   ￫ error[E2001]
   ￮ command 'split' only allowed in interactive mode
  
   ￫ error[E2001]
   ￮ command 'show' only allowed in interactive mode
  
   ￫ error[E2001]
   ￮ command 'echo in' only allowed in interactive mode
  
   ￫ error[E2001]
   ￮ command 'synth in' only allowed in interactive mode
  
   ￫ error[E2001]
   ￮ command 'about in' only allowed in interactive mode
  
   ￫ error[E2001]
   ￮ command 'solve' only allowed in interactive mode
  
  [1]

  $ narya -fake-interact 'def x : Type ≔ ? solve 7 ≔ Type'
   ￫ info[I0000]
   ￮ constant x defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     Type
  
   ￫ error[E3001]
   ￮ no open hole numbered 7
  
