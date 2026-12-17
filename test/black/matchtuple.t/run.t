Matching against tuple patterns

  $ narya -v matchtuple.ny -e 'about swap' -e 'about Σbool' -e 'about assoc' -e 'about third' -e 'about fst' -e 'about firsts' -e 'about both' -e 'about nonvar' -e 'about synthesizing'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant List defined
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant triple defined
  
   ￫ info[I0000]
   ￮ constant swap defined
  
   ￫ info[I0000]
   ￮ constant swap_tuple defined
  
   ￫ info[I0000]
   ￮ constant swap_eta defined
  
   ￫ info[I0000]
   ￮ constant swap_refl defined
  
   ￫ info[I0000]
   ￮ constant Σbool defined
  
   ￫ info[I0000]
   ￮ constant assoc defined
  
   ￫ info[I0000]
   ￮ constant assoc_tuple defined
  
   ￫ info[I0000]
   ￮ constant third defined
  
   ￫ info[I0000]
   ￮ constant fst defined
  
   ￫ info[I0000]
   ￮ constant firsts defined
  
   ￫ info[I0000]
   ￮ constant firsts_test defined
  
   ￫ info[I0000]
   ￮ constant both defined
  
   ￫ hint[E1103]
   ￭ $TESTCASE_ROOT/matchtuple.ny
   66 | def nonvar (A B : Type) (f : A → prod A B) (x : A) : B ≔ match f x [
      ^ match will not refine the goal or context (discriminee is not a variable);
        to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ info[I0000]
   ￮ constant nonvar defined
  
   ￫ hint[E1103]
   ￭ $TESTCASE_ROOT/matchtuple.ny
   70 | def synthesizing (A B : Type) (u : prod A B) ≔ match u [
      ^ match will not refine the goal or context (match in synthesizing position);
        to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ info[I0000]
   ￮ constant synthesizing defined
  
   ￫ hint[E1103]
   ￭ $TESTCASE_ROOT/matchtuple.ny
   74 | def deepnonvar (g : bool → prod bool bool) (t : bool) : bool ≔ match g t [
      ^ match will not refine the goal or context (discriminee is not a variable);
        to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ info[I0000]
   ￮ constant deepnonvar defined
  
   ￫ info[I0000]
   ￮ constant deepnonvar_test defined
  
   ￫ hint[E1103]
   ￭ $TESTCASE_ROOT/matchtuple.ny
   86 |   ≔ match g t [ (true., q) ↦ h q | (false., q) ↦ k q ]
      ^ match will not refine the goal or context (discriminee is not a variable);
        to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ info[I0000]
   ￮ constant deepnonvar_dep defined
  
   ￫ info[I0000]
   ￮ constant nondep defined
  
   ￫ info[I0000]
   ￮ constant nonvar_let defined
  
  A B u ↦ match u [ (a, b) ↦ (b, a) ]
    : (A : Type) (B : Type) (u : prod A B) → prod B A
  
  P f u ↦ match u [ (fst, p) ↦ match fst [ false. ↦ p | true. ↦ f p ] ]
    : (P : bool → Type) (f : P true. → P false.) (u : Σ bool P) → P false.
  
  A B C u ↦ match u [ (fst, c) ↦ match fst [ (a, b) ↦ (a, (b, c)) ] ]
    : (A : Type) (B : Type) (C : Type) (u : prod (prod A B) C)
      → prod A (prod B C)
  
  A B C u ↦ match u [ (one ≔ one, two ≔ two, three ≔ c) ↦ c ]
    : (A : Type) (B : Type) (C : Type) (u : triple A B C) → C
  
  A B 𝑥 ↦ match 𝑥 [ (a, snd) ↦ a ]
    : (A : Type) (B : Type) → prod A B → A
  
  𝑥 ↦
  match 𝑥 [
  | cons. x rest ↦ match x [
    | (fst, n) ↦ match fst [
      | suc. m ↦ cons. m (firsts rest)
      | zero. ↦ cons. n (firsts rest)]]
  | nil. ↦ nil.]
    : List (prod ℕ ℕ) → List ℕ
  
  u b ↦
  match u [
  | (fst, c) ↦ match fst [
    | false. ↦
        let 𝑥 ≔ b in
        false.
    | true. ↦ match b [ false. ↦ false. | true. ↦ c ]]]
    : (u : prod bool bool) (b : bool) → bool
  
  A B f x ↦ match f x [ (fst, b) ↦ b ]
    : (A : Type) (B : Type) (f : A → prod A B) (x : A) → B
  
  A B u ↦ match u [ (a, b) ↦ (b, a) ]
    : (A : Type) (B : Type) (u : prod A B) → prod B A
  

Hole contexts

  $ narya -v holes.ny
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant triple defined
  
   ￫ info[I0000]
   ￮ constant refine defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     P : bool → Type
     Q : Σ bool P → Type
     a : bool
     p : P a
     u ≔ (a, p) : Σ bool P
     ----------------------------------------------------------------------
     Q (a, p)
  
   ￫ info[I0000]
   ￮ constant deep defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     P : bool → Type
     Q : Σ bool P → Type
     𝑥 ≔ true. : bool (not in scope)
     p : P true.
     u ≔ (true., p) : Σ bool P
     ----------------------------------------------------------------------
     Q (true., p)
  
   ￫ info[I3003]
   ￮ hole ?2:
     
     P : bool → Type
     Q : Σ bool P → Type
     𝑥 ≔ false. : bool (not in scope)
     p : P false.
     u ≔ (false., p) : Σ bool P
     ----------------------------------------------------------------------
     Q (false., p)
  
   ￫ hint[E1103]
   ￭ $TESTCASE_ROOT/holes.ny
   17 | def nonvar (A B : Type) (f : A → prod A B) (x : A) : B ≔ match f x [
      ^ match will not refine the goal or context (discriminee is not a variable);
        to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ info[I0000]
   ￮ constant nonvar defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?3:
     
     A : Type
     B : Type
     f : A → prod A B
     x : A
     a : A
     b : B
     ----------------------------------------------------------------------
     B
  
   ￫ hint[E1103]
   ￭ $TESTCASE_ROOT/holes.ny
   22 |   match v [ (b, a) ↦ ? ]
      ^ match will not refine the goal or context (discriminee is let-bound);
        to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ info[I0000]
   ￮ constant letbound defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?4:
     
     A : Type
     B : Type
     u : prod A B
     v ≔ (u .snd, u .fst) : prod B A
     b : B
     a : A
     ----------------------------------------------------------------------
     A
  
   ￫ info[I0000]
   ￮ constant letvar defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?5:
     
     A : Type
     B : Type
     a : A
     b : B
     u ≔ (a, b) : prod A B
     v ≔ (a, b) : prod A B
     ----------------------------------------------------------------------
     B
  
   ￫ info[I0000]
   ￮ constant reordered defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?6:
     
     A : Type
     B : Type
     C : Type
     a : A
     b : B
     c : C
     u ≔ (one ≔ a, two ≔ b, three ≔ c) : triple A B C
     ----------------------------------------------------------------------
     C
  
   ￫ error[E3002]
   ￮ file holes.ny contains open holes
  
  [1]

Errors

  $ narya matchtuple.ny -e 'def e (u : prod bool bool) : bool ≔ match u [ (a, true.) ↦ a | (fst ≔ a, false.) ↦ a ]'
   ￫ error[E1306]
   ￭ command-line exec string
   1 | def e (u : prod bool bool) : bool ≔ match u [ (a, true.) ↦ a | (fst ≔ a, false.) ↦ a ]
     ^ inconsistent patterns in match
  
  [1]

  $ narya matchtuple.ny -e 'def e (u : prod bool bool) : bool ≔ match u [ (a, b) ↦ a | true. ↦ true. ]'
   ￫ error[E1306]
   ￭ command-line exec string
   1 | def e (u : prod bool bool) : bool ≔ match u [ (a, b) ↦ a | true. ↦ true. ]
     ^ inconsistent patterns in match
  
  [1]

  $ narya matchtuple.ny -e 'def e (u : prod bool bool) : bool ≔ match u [ (a, b) ↦ a | (c, d) ↦ c ]'
   ￫ error[E1307]
   ￭ command-line exec string
   1 | def e (u : prod bool bool) : bool ≔ match u [ (a, b) ↦ a | (c, d) ↦ c ]
     ^ overlapping patterns in match
  
  [1]

  $ narya matchtuple.ny -e 'def e (n : ℕ) : bool ≔ match n [ (a, b) ↦ a ]'
   ￫ error[E0906]
   ￭ command-line exec string
   1 | def e (n : ℕ) : bool ≔ match n [ (a, b) ↦ a ]
     ^ matching tuple pattern against non-record type ℕ
  
  [1]

  $ narya matchtuple.ny -e 'def e (u : prod bool bool) : bool ≔ match u [ (a, b, c) ↦ a ]'
   ￫ error[E0908]
   ￭ command-line exec string
   1 | def e (u : prod bool bool) : bool ≔ match u [ (a, b, c) ↦ a ]
     ^ too many un-labeled fields in tuple pattern
  
  [1]

  $ narya matchtuple.ny -e 'def e (u : triple bool bool bool) : bool ≔ match u [ (a, b) ↦ a ]'
   ￫ error[E0907]
   ￭ command-line exec string
   1 | def e (u : triple bool bool bool) : bool ≔ match u [ (a, b) ↦ a ]
     ^ record field 'three' missing in tuple pattern
  
  [1]

  $ narya matchtuple.ny -e 'def e (u : prod bool bool) : bool ≔ match u [ (true., b) ↦ b ]'
   ￫ error[E1300]
   ￭ command-line exec string
   1 | def e (u : prod bool bool) : bool ≔ match u [ (true., b) ↦ b ]
     ^ missing match clause for constructor false
  
  [1]

  $ narya matchtuple.ny -e 'def e (u : prod bool bool) : bool ≔ match u [ (a, b) ⤇ a ]'
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def e (u : prod bool bool) : bool ≔ match u [ (a, b) ⤇ a ]
     ^ cube abstraction not allowed for zero-dimensional match
  
  [1]

  $ narya matchtuple.ny -e 'def e (u : prod bool bool) : bool ≔ match u return _ ↦ prod bool bool [ (a, b) ↦ a ]'
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def e (u : prod bool bool) : bool ≔ match u return _ ↦ prod bool bool [ (a, b) ↦ a ]
     ^ term synthesized type
         bool
       but is being checked against type
         prod bool bool
       unequal head constants:
         bool
       does not equal
         prod
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def e (u : prod bool bool) : bool ≔ match u return _ ↦ prod bool bool [ (a, b) ↦ a ]
     ^ term synthesized type
         prod bool bool
       but is being checked against type
         bool
       unequal head constants:
         prod
       does not equal
         bool
  
  [1]

A match against a term that isn't a variable doesn't refine the goal, so the goal can't depend on the term

  $ narya -v -e 'def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )' -e 'def e (A B : Type) (P : prod A B → Type) (p : (a : A) (b : B) → P (a, b)) (f : A → prod A B) (x : A) : P (f x) ≔ match f x [ (a, b) ↦ p a b ]'
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ hint[E1103]
   ￭ command-line exec string
   1 | def e (A B : Type) (P : prod A B → Type) (p : (a : A) (b : B) → P (a, b)) (f : A → prod A B) (x : A) : P (f x) ≔ match f x [ (a, b) ↦ p a b ]
     ^ match will not refine the goal or context (discriminee is not a variable);
       to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def e (A B : Type) (P : prod A B → Type) (p : (a : A) (b : B) → P (a, b)) (f : A → prod A B) (x : A) : P (f x) ≔ match f x [ (a, b) ↦ p a b ]
     ^ term synthesized type
         P (a, b)
       but is being checked against type
         P (f x)
       unequal head variables:
         a
       does not equal
         f
  
  [1]

Labels can put the components of a tuple pattern in a different order from the fields

  $ narya -v reorder.ny -e 'about rotate' -e 'about middle' -e 'about deep'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant triple defined
  
   ￫ info[I0000]
   ￮ constant rotate defined
  
   ￫ info[I0000]
   ￮ constant rotate_tuple defined
  
   ￫ info[I0000]
   ￮ constant middle defined
  
   ￫ info[I0000]
   ￮ constant middle_tuple defined
  
   ￫ info[I0000]
   ￮ constant deep defined
  
  A B C u ↦ match u [ (a, b, three ≔ c) ↦ (c, a, b) ]
    : (A : Type) (B : Type) (C : Type) (u : triple A B C) → triple C A B
  
  A B C u ↦ match u [ (b, a, three ≔ c) ↦ b ]
    : (A : Type) (B : Type) (C : Type) (u : triple A B C) → A
  
  P f u ↦
  match u [ (fst ≔ fst, snd ≔ p) ↦ match fst [ false. ↦ p | true. ↦ f p ] ]
    : (P : bool → Type) (f : P true. → P false.) (u : Σ bool P) → P false.
  

Modal variables and window modalities

  $ narya -v modal.ny -e 'about swap' -e "about swap'" -e 'about deep'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant swap defined
  
   ￫ info[I0000]
   ￮ constant swap' defined
  
   ￫ info[I0000]
   ￮ constant swap_tuple defined
  
   ￫ info[I0000]
   ￮ constant swap_eta defined
  
   ￫ info[I0000]
   ￮ constant deep defined
  
  A B u ↦ match (u :♭| _) [ (a, b) ↦ (b, a) ]
    : (A :♭| Type) (B :♭| Type) (u :♭| prod A B) → prod B A
  
  A B u ↦ match (u :♭| _) [ (a, b) ↦ (b, a) ]
    : (A :♭| Type) (B :♭| Type) (u :♭| prod A B) → prod B A
  
  u ↦
  match (u :♭| _) [
  | (fst, b) ↦ match (fst :♭| _) [ false. ↦ false. | true. ↦ b ]]
    : (u :♭| prod bool bool) → bool
  

  $ narya -v modalholes.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant hole defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A :♭| Type
     B :♭| Type
     Q : (v :♭| prod A B) → Type
     a :♭| A
     b :♭| B
     u ≔ (a, b) :♭| prod A B
     ----------------------------------------------------------------------
     Q (a, b)
  
   ￫ error[E3002]
   ￮ file modalholes.ny contains open holes
  
  [1]

A window modality other than the variable's annotation doesn't refine, but the discriminee can still be split under it if there is a unique key relating them, and the new variables get the window as their annotation

  $ narya -v modal.ny -e 'def e (A B :♭| Type) (u :♭| prod A B) (g : (x :♯| A) → B) : B ≔ match (u :♯| _) [ (a, b) ↦ g a ]' 2>&1 | sed -n '/hint/,$p'
   ￫ hint[E1103]
   ￭ command-line exec string
   1 | def e (A B :♭| Type) (u :♭| prod A B) (g : (x :♯| A) → B) : B ≔ match (u :♯| _) [ (a, b) ↦ g a ]
     ^ match will not refine the goal or context (window modality isn't discriminee's annotation);
       to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ info[I0000]
   ￮ constant e defined
  

  $ narya -v modal.ny -e 'def e (A B : Type) (u : prod A B) : A ≔ match (u :♭| _) [ (a, b) ↦ a ]' 2>&1 | sed -n '/hint/,$p'
   ￫ hint[E1103]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ match (u :♭| _) [ (a, b) ↦ a ]
     ^ match will not refine the goal or context (window modality isn't discriminee's annotation);
       to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ match (u :♭| _) [ (a, b) ↦ a ]
     ^ use of id variable behind ♭ lock requires a key
  

  $ narya discrete.ny -e 'echo rel (h (zero., suc. zero.)) n2 .fst' -e 'echo rel (h (zero., suc. zero.)) n2 .snd'
  rel 0
    : N⁽ᵖ⁾ 0 0
  
  n2
    : N⁽ᵖ⁾ n0 n1
  

Modal fields

  $ narya -v modalfields.ny -e 'about swap' -e 'about join'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant swap defined
  
   ￫ info[I0000]
   ￮ constant swap_eta defined
  
   ￫ info[I0000]
   ￮ constant swap_tuple defined
  
   ￫ info[I0000]
   ￮ constant pred defined
  
   ￫ info[I0000]
   ￮ constant ♯ defined
  
   ￫ info[I0000]
   ￮ constant join defined
  
   ￫ info[I0000]
   ￮ constant join_tuple defined
  
  u ↦ match u [ (a ≔ p, b ≔ q) ↦ (p, q) ]
    : (u : M) → M
  
  A x ↦ match x [ (_ ≔ ♯) ↦ match (♯ :♯| _) [ (_ ≔ y) ↦ (_ ≔ y) ] ]
    : (A :♯| Type) (x : ♯ (♯ A)) → ♯ A
  

  $ narya -v modalfieldholes.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant N defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant ♯ defined
  
   ￫ info[I0000]
   ￮ constant fields defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     Q : M → Type
     p :♯| N
     q : N
     u ≔ (p, q) : M
     ----------------------------------------------------------------------
     Q (p, q)
  
   ￫ info[I0000]
   ￮ constant nested defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     A :♯| Type
     y :♯♯| A
     𝑥 ≔ (_ ≔ y) :♯| ♯ A (not in scope)
     x ≔ (_ ≔ (_ ≔ y)) : ♯ (♯ A)
     ----------------------------------------------------------------------
     ♯ A
  
   ￫ error[E3002]
   ￮ file modalfieldholes.ny contains open holes
  
  [1]

Higher-dimensional record types


  $ narya -v higherholes.ny
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant vertex defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A : Type
     B : A → Type
     a : A
     b : B a
     u.0 ≔ (a, b) : Σ A B
     u.1 : Σ A B
     u.2 : Σ⁽ᵉ⁾ (Id A) (Id B) (a, b) u.1
     ----------------------------------------------------------------------
     Σ⁽ᵉ⁾ (Id A) (Id B) (a, b) u.1
  
   ￫ error[E3002]
   ￮ file higherholes.ny contains open holes
  
  [1]

A higher-dimensional match against a tuple pattern binds ordinary variables, so it can't use ⤇

  $ narya matchtuple.ny -e 'def e (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1) : Id A (u0 .fst) (u1 .fst) ≔ match u2 [ (a, b) ⤇ a ]'
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def e (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1) : Id A (u0 .fst) (u1 .fst) ≔ match u2 [ (a, b) ⤇ a ]
     ^ cube abstraction not allowed for zero-dimensional match
  
  [1]

  $ narya matchtuple.ny -e 'def e (A B : Type) : Id ((u : prod A B) → A) (u ↦ u .fst) (u ↦ u .fst) ≔ u ⤇ match u.2 [ (a, b) ⤇ a ]'
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def e (A B : Type) : Id ((u : prod A B) → A) (u ↦ u .fst) (u ↦ u .fst) ≔ u ⤇ match u.2 [ (a, b) ⤇ a ]
     ^ cube abstraction not allowed for zero-dimensional match
  
  [1]

  $ narya matchtuple.ny -e 'def e (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1) ≔ match u2 return _ ↦ Id A (u0 .fst) (u1 .fst) [ (a, b) ⤇ a ]'
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def e (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1) ≔ match u2 return _ ↦ Id A (u0 .fst) (u1 .fst) [ (a, b) ⤇ a ]
     ^ cube abstraction not allowed for zero-dimensional match
  
  [1]

Explicit motives

  $ narya -v explicit.ny -e 'about ind' -e 'about nested' -e 'about higher' -e 'about higher_app' -e 'about sqswap' -e 'display implicits ≔ on' -e 'about higher'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant ind defined
  
   ￫ info[I0000]
   ￮ constant ind_tuple defined
  
   ￫ info[I0000]
   ￮ constant nested defined
  
   ￫ info[I0000]
   ￮ constant ind0 defined
  
   ￫ info[I0000]
   ￮ constant higher defined
  
   ￫ info[I0000]
   ￮ constant higher_tuple defined
  
   ￫ info[I0000]
   ￮ constant higher_app defined
  
   ￫ info[I0000]
   ￮ constant swp defined
  
   ￫ info[I0000]
   ￮ constant sqswap defined
  
   ￫ info[I0000]
   ￮ constant sqswap_eta defined
  
   ￫ info[I0000]
   ￮ constant nested_app defined
  
  A B P f g t ↦ match g t return v ↦ P v [ (a, b) ↦ f a b ]
    : (A : Type) (B : Type) (P : prod A B → Type)
      (f : (a : A) (b : B) → P (a, b)) (g : bool → prod A B) (t : bool)
      → P (g t)
  
  P Q u x y ↦
  match u return v ↦ Q v [
  | (fst, p) ↦ match fst [ false. ↦ y p | true. ↦ x p ]]
    : (P : bool → Type) (Q : Σ bool P → Type) (u : Σ bool P)
      (x : (p : P true.) → Q (true., p)) (y : (p : P false.) → Q (false., p))
      → Q u
  
  A B P f u0 u1 u2 ↦
  match u2 return v ↦ Id P v (ind0 A B P f u0) (ind0 A B P f u1) [
  | (a, b) ↦ ap f a b]
    : (A : Type) (B : Type) (P : prod A B → Type)
      (f : (a : A) (b : B) → P (a, b)) (u0 : prod A B) (u1 : prod A B)
      (u2 : prod⁽ᵉ⁾ (Id A) (Id B) u0 u1)
      → Id P u2 (f (u0 .fst) (u0 .snd)) (f (u1 .fst) (u1 .snd))
  
  A B P f g0 g1 g2 t ↦
  match g2 (refl t)
      return v ↦ Id P v (ind0 A B P f (g0 t)) (ind0 A B P f (g1 t)) [
  | (a, b) ↦ ap f a b]
    : (A : Type) (B : Type) (P : prod A B → Type)
      (f : (a : A) (b : B) → P (a, b)) (g0 : bool → prod A B)
      (g1 : bool → prod A B)
      (g2
      : {𝑥₀ : bool} {𝑥₁ : bool} (𝑥₂ : bool⁽ᵉ⁾ 𝑥₀ 𝑥₁)
        →⁽ᵉ⁾ prod⁽ᵉ⁾ (Id A) (Id B) (g0 𝑥₀) (g1 𝑥₁)) (t : bool)
      → Id P (g2 (refl t)) (f (g0 t .fst) (g0 t .snd))
          (f (g1 t .fst) (g1 t .snd))
  
  A B ↦ u ⤇
  match u.22
      return 𝑥 ↦
             (prod B A)⁽ᵉ⁾⁽ᵉ⁾ (ap (swp A B) u.02) (ap (swp A B) u.12)
               (ap (swp A B) u.20) (ap (swp A B) u.21) [ (a, b) ↦ (b, a) ]
    : (A : Type) (B : Type)
      → {𝑥₀₀ : prod A B} {𝑥₀₁ : prod A B}
        {𝑥₀₂ : prod⁽ᵉ⁾ (Id A) (Id B) 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : prod A B}
        {𝑥₁₁ : prod A B} {𝑥₁₂ : prod⁽ᵉ⁾ (Id A) (Id B) 𝑥₁₀ 𝑥₁₁}
        {𝑥₂₀ : prod⁽ᵉ⁾ (Id A) (Id B) 𝑥₀₀ 𝑥₁₀}
        {𝑥₂₁ : prod⁽ᵉ⁾ (Id A) (Id B) 𝑥₀₁ 𝑥₁₁}
        (𝑥₂₂ : prod⁽ᵉᵉ⁾ A⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
        →⁽ᵉᵉ⁾ prod⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ A⁽ᵉᵉ⁾ (ap swp (Id A) (Id B) 𝑥₀₂)
                (ap swp (Id A) (Id B) 𝑥₁₂) (ap swp (Id A) (Id B) 𝑥₂₀)
                (ap swp (Id A) (Id B) 𝑥₂₁)
  
   ￫ info[I0101]
   ￮ display set implicits to on
  
  A B P f u0 u1 u2 ↦
  match u2 return v ↦ Id P {u0} {u1} v (ind0 A B P f u0) (ind0 A B P f u1) [
  | (a, b) ↦ ap f {u0 .fst} {u1 .fst} a {u0 .snd} {u1 .snd} b]
    : (A : Type) (B : Type) (P : prod A B → Type)
      (f : (a : A) (b : B) → P (a, b)) (u0 : prod A B) (u1 : prod A B)
      (u2 : prod⁽ᵉ⁾ {A} {A} (Id A) {B} {B} (Id B) u0 u1)
      → Id P {u0} {u1} u2 (f (u0 .fst) (u0 .snd)) (f (u1 .fst) (u1 .snd))
  

Higher-dimensional splits

  $ narya -v cube.ny -e 'about swap' -e 'about swapcube' -e 'about second' -e 'about deep' -e 'about deep_cube' -e 'axiom A : Type' -e 'axiom B : Type' -e 'axiom v0 : prod A B' -e 'axiom v1 : prod A B' -e 'axiom v2 : Id (prod A B) v0 v1' -e 'echo refl (swap A B) (refl v0) (refl v1) (refl v2) .fst'
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant swap defined
  
   ￫ info[I0000]
   ￮ constant swap_tuple defined
  
   ￫ info[I0000]
   ￮ constant swap_eta defined
  
   ￫ info[I0000]
   ￮ constant swapcube defined
  
   ￫ info[I0000]
   ￮ constant swapcube_eta defined
  
   ￫ info[I0000]
   ￮ constant second defined
  
   ￫ info[I0000]
   ￮ constant swapfaces defined
  
   ￫ info[I0000]
   ￮ constant D defined
  
   ￫ info[I0000]
   ￮ constant sndD defined
  
   ￫ info[I0000]
   ￮ constant deep defined
  
   ￫ info[I0000]
   ￮ constant deep_cube defined
  
   ￫ hint[E1103]
   ￭ $TESTCASE_ROOT/cube.ny
   65 |   ≔ match u2 [ (a, b) ↦ refl f a a ]
      ^ match will not refine the goal or context (match in synthesizing position);
        to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ info[I0000]
   ￮ constant synth_cube defined
  
   ￫ info[I0000]
   ￮ constant synth_cube_test defined
  
  A B u0 u1 u2 ↦ match u2 [ (a, b) ↦ (b, a) ]
    : (A : Type) (B : Type) (u0 : prod A B) (u1 : prod A B)
      (u2 : prod⁽ᵉ⁾ (Id A) (Id B) u0 u1)
      → prod⁽ᵉ⁾ (Id B) (Id A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst)
  
  A B ↦ u ⤇ match u.2 [ (a, b) ↦ (b, a) ]
    : (A : Type) (B : Type)
      → {u₀ : prod A B} {u₁ : prod A B} (u₂ : prod⁽ᵉ⁾ (Id A) (Id B) u₀ u₁)
        →⁽ᵉ⁾ prod⁽ᵉ⁾ (Id B) (Id A) (u₀ .snd, u₀ .fst) (u₁ .snd, u₁ .fst)
  
  u0 u1 u2 ↦
  match u0 [
  | (fst, snd) ↦ match u1 [
    | (fst′, snd′) ↦ match u2 [
      | (fst″, b) ↦ match fst″ [ false. ⤇ b | true. ⤇ b ]]]]
    : (u0 : prod bool bool) (u1 : prod bool bool)
      (u2 : prod⁽ᵉ⁾ bool⁽ᵉ⁾ bool⁽ᵉ⁾ u0 u1)
      → bool⁽ᵉ⁾ (u0 .snd) (u1 .snd)
  
  A B d0 d1 d2 ↦
  match d2 [
  | c. {𝑥} {𝑦} 𝑧 ↦ match 𝑥 [
    | (a0, b0) ↦ match 𝑦 [ (a1, b1) ↦ match 𝑧 [ (a, b) ↦ b ] ]]]
    : (A : Type) (B : Type) (d0 : D A B) (d1 : D A B)
      (d2 : D⁽ᵉ⁾ (Id A) (Id B) d0 d1)
      → Id B (sndD A B d0) (sndD A B d1)
  
  A B d0 d1 d2 ↦ match d2 [ c. 𝑥 ⤇ match 𝑥.2 [ (a, b) ↦ b ] ]
    : (A : Type) (B : Type) (d0 : D A B) (d1 : D A B)
      (d2 : D⁽ᵉ⁾ (Id A) (Id B) d0 d1)
      → Id B (sndD A B d0) (sndD A B d1)
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom v0 assumed
  
   ￫ info[I0001]
   ￮ axiom v1 assumed
  
   ￫ info[I0001]
   ￮ axiom v2 assumed
  
  refl v2 .snd
    : B⁽ᵉᵉ⁾ (refl v0 .snd) (refl v1 .snd) (v2 .snd) (v2 .snd)
  

  $ narya -v cubeholes.ny
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant separate defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A : Type
     B : Type
     u0 : prod A B
     u1 : prod A B
     Q : (v0 : prod A B) (v1 : prod A B) → prod⁽ᵉ⁾ (Id A) (Id B) v0 v1 → Type
     a : Id A (u0 .fst) (u1 .fst)
     b : Id B (u0 .snd) (u1 .snd)
     u2 ≔ (a, b) : prod⁽ᵉ⁾ (Id A) (Id B) u0 u1
     ----------------------------------------------------------------------
     Q u0 u1 (a, b)
  
   ￫ info[I0000]
   ￮ constant cube defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     A : Type
     B : A → Type
     u.0 : Σ A B
     u.1 : Σ A B
     a : Id A (u.0 .fst) (u.1 .fst)
     b : Id B a (u.0 .snd) (u.1 .snd)
     u.2 ≔ (a, b) : Σ⁽ᵉ⁾ (Id A) (Id B) u.0 u.1
     ----------------------------------------------------------------------
     Σ⁽ᵉ⁾ (Id A) (Id B) u.0 u.1
  
   ￫ hint[E1101]
   ￭ $TESTCASE_ROOT/cubeholes.ny
   21 |   ≔ match u2 [ (true., b) ↦ ? | (false., b) ↦ ? ]
      ^ match will not refine the goal or context (index is not a free variable):
          u0 .fst
  
   ￫ info[I0000]
   ￮ constant nested defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?2:
     
     u0 : prod bool bool
     u1 : prod bool bool
     Q : (v0 : prod bool bool) (v1 : prod bool bool) →
         prod⁽ᵉ⁾ bool⁽ᵉ⁾ bool⁽ᵉ⁾ v0 v1
         → Type
     𝑥 : bool⁽ᵉ⁾ (u0 .fst) (u1 .fst) (not in scope)
     b : bool⁽ᵉ⁾ (u0 .snd) (u1 .snd)
     u2 ≔ (𝑥, b) : prod⁽ᵉ⁾ bool⁽ᵉ⁾ bool⁽ᵉ⁾ u0 u1
     ----------------------------------------------------------------------
     Q u0 u1 (𝑥, b)
  
   ￫ info[I3003]
   ￮ hole ?3:
     
     u0 : prod bool bool
     u1 : prod bool bool
     Q : (v0 : prod bool bool) (v1 : prod bool bool) →
         prod⁽ᵉ⁾ bool⁽ᵉ⁾ bool⁽ᵉ⁾ v0 v1
         → Type
     𝑥 : bool⁽ᵉ⁾ (u0 .fst) (u1 .fst) (not in scope)
     b : bool⁽ᵉ⁾ (u0 .snd) (u1 .snd)
     u2 ≔ (𝑥, b) : prod⁽ᵉ⁾ bool⁽ᵉ⁾ bool⁽ᵉ⁾ u0 u1
     ----------------------------------------------------------------------
     Q u0 u1 (𝑥, b)
  
   ￫ info[I0000]
   ￮ constant nested_boundary defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?4:
     
     Q : (v0 : prod bool bool) (v1 : prod bool bool) →
         prod⁽ᵉ⁾ bool⁽ᵉ⁾ bool⁽ᵉ⁾ v0 v1
         → Type
     𝑧 ≔ true. : bool (not in scope)
     b0 : bool
     u0 ≔ (true., b0) : prod bool bool
     𝑦 ≔ true. : bool (not in scope)
     b1 : bool
     u1 ≔ (true., b1) : prod bool bool
     𝑥 ≔ true. : bool⁽ᵉ⁾ true. true. (not in scope)
     b : bool⁽ᵉ⁾ b0 b1
     u2 ≔ (true., b) : prod⁽ᵉ⁾ bool⁽ᵉ⁾ bool⁽ᵉ⁾ (true., b0) (true., b1)
     ----------------------------------------------------------------------
     Q (true., b0) (true., b1) (true., b)
  
   ￫ info[I3003]
   ￮ hole ?5:
     
     Q : (v0 : prod bool bool) (v1 : prod bool bool) →
         prod⁽ᵉ⁾ bool⁽ᵉ⁾ bool⁽ᵉ⁾ v0 v1
         → Type
     𝑧 ≔ false. : bool (not in scope)
     b0 : bool
     u0 ≔ (false., b0) : prod bool bool
     𝑦 ≔ false. : bool (not in scope)
     b1 : bool
     u1 ≔ (false., b1) : prod bool bool
     𝑥 ≔ false. : bool⁽ᵉ⁾ false. false. (not in scope)
     b : bool⁽ᵉ⁾ b0 b1
     u2 ≔ (false., b) : prod⁽ᵉ⁾ bool⁽ᵉ⁾ bool⁽ᵉ⁾ (false., b0) (false., b1)
     ----------------------------------------------------------------------
     Q (false., b0) (false., b1) (false., b)
  
   ￫ info[I0000]
   ￮ constant boundary defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?6:
     
     A : Type
     B : Type
     f : bool → prod A B
     u1 : prod A B
     Q : prod⁽ᵉ⁾ (Id A) (Id B) (f true.) u1 → Type
     a : Id A (f true. .fst) (u1 .fst)
     b : Id B (f true. .snd) (u1 .snd)
     u2 ≔ (a, b) : prod⁽ᵉ⁾ (Id A) (Id B) (f true.) u1
     ----------------------------------------------------------------------
     Q (a, b)
  
   ￫ info[I0000]
   ￮ constant cycle defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?7:
     
     A : Type
     B : Type
     f : prod A B → prod A B
     u0 : prod A B
     Q : prod⁽ᵉ⁾ (Id A) (Id B) u0 (f u0) → Type
     a : Id A (u0 .fst) (f u0 .fst)
     b : Id B (u0 .snd) (f u0 .snd)
     u2 ≔ (a, b) : prod⁽ᵉ⁾ (Id A) (Id B) u0 (f u0)
     ----------------------------------------------------------------------
     Q (a, b)
  
   ￫ info[I0000]
   ￮ constant swap defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?8:
     
     A : Type
     u0 : prod A A
     Q : prod⁽ᵉ⁾ (Id A) (Id A) u0 (u0 .snd, u0 .fst) → Type
     a : Id A (u0 .fst) (u0 .snd)
     b : Id A (u0 .snd) (u0 .fst)
     u2 ≔ (a, b) : prod⁽ᵉ⁾ (Id A) (Id A) u0 (u0 .snd, u0 .fst)
     ----------------------------------------------------------------------
     Q (a, b)
  
   ￫ info[I0000]
   ￮ constant indirect defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?9:
     
     A : Type
     B : Type
     P : prod A B → Type
     h : (v : prod A B) → P v → prod A B
     u0 : prod A B
     g : P u0
     Q : prod⁽ᵉ⁾ (Id A) (Id B) u0 (h u0 g) → Type
     a : Id A (u0 .fst) (h u0 g .fst)
     b : Id B (u0 .snd) (h u0 g .snd)
     u2 ≔ (a, b) : prod⁽ᵉ⁾ (Id A) (Id B) u0 (h u0 g)
     ----------------------------------------------------------------------
     Q (a, b)
  
   ￫ hint[E1103]
   ￭ $TESTCASE_ROOT/cubeholes.ny
   61 |   ≔ match g true. [ (a, b) ↦ ? ]
      ^ match will not refine the goal or context (discriminee is not a variable);
        to bind the pattern variables to the fields of the discriminee, use 'let' instead
  
   ￫ info[I0000]
   ￮ constant term defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?10:
     
     A : Type
     B : Type
     u0 : prod A B
     u1 : prod A B
     g : bool → prod⁽ᵉ⁾ (Id A) (Id B) u0 u1
     Q : (v0 : prod A B) (v1 : prod A B) → prod⁽ᵉ⁾ (Id A) (Id B) v0 v1 → Type
     a : Id A (u0 .fst) (u1 .fst)
     b : Id B (u0 .snd) (u1 .snd)
     ----------------------------------------------------------------------
     Q u0 u1 (g true.)
  
   ￫ info[I0000]
   ￮ constant idf defined
  
   ￫ info[I0000]
   ￮ constant subcube defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?11:
     
     A : Type
     B : Type
     u.00 : prod A B
     u.01 : prod A B
     a : Id A (u.00 .fst) (u.01 .fst)
     b : Id B (u.00 .snd) (u.01 .snd)
     u.02 ≔ (a, b) : prod⁽ᵉ⁾ (Id A) (Id B) u.00 u.01
     u.10 : prod A B
     u.11 : prod A B
     u.12 : prod⁽ᵉ⁾ (Id A) (Id B) u.10 u.11
     u.20 : prod⁽ᵉ⁾ (Id A) (Id B) u.00 u.10
     u.21 : prod⁽ᵉ⁾ (Id A) (Id B) u.01 u.11
     u.22 : prod⁽ᵉᵉ⁾ A⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ {u.00} {u.01} (a, b) u.12 u.20 u.21
     ----------------------------------------------------------------------
     prod⁽ᵉᵉ⁾ A⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ {u.00} {u.01} (a, b) u.12 u.20 u.21
  
   ￫ info[I0000]
   ￮ constant square defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?12:
     
     A : Type
     B : Type
     u.00 : prod A B
     u.01 : prod A B
     u.02 : prod⁽ᵉ⁾ (Id A) (Id B) u.00 u.01
     u.10 : prod A B
     u.11 : prod A B
     u.12 : prod⁽ᵉ⁾ (Id A) (Id B) u.10 u.11
     u.20 : prod⁽ᵉ⁾ (Id A) (Id B) u.00 u.10
     u.21 : prod⁽ᵉ⁾ (Id A) (Id B) u.01 u.11
     a : A⁽ᵉᵉ⁾ (u.02 .fst) (u.12 .fst) (u.20 .fst) (u.21 .fst)
     b : B⁽ᵉᵉ⁾ (u.02 .snd) (u.12 .snd) (u.20 .snd) (u.21 .snd)
     u.22 ≔ (a, b) : prod⁽ᵉᵉ⁾ A⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ u.02 u.12 u.20 u.21
     ----------------------------------------------------------------------
     prod⁽ᵉᵉ⁾ A⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ u.02 u.12 u.20 u.21
  
   ￫ info[I0000]
   ￮ constant faces defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?13:
     
     A : Type
     B : Type
     a0 : A
     b0 : B
     a1 : A
     b1 : B
     a2 : Id A a0 a1
     b2 : Id B b0 b1
     u.0 ≔ (a0, b0) : prod A B
     u.1 ≔ (a1, b1) : prod A B
     u.2 ≔ (a2, b2) : prod⁽ᵉ⁾ (Id A) (Id B) (a0, b0) (a1, b1)
     ----------------------------------------------------------------------
     prod⁽ᵉ⁾ (Id A) (Id B) (a0, b0) (a1, b1)
  
   ￫ info[I0000]
   ￮ constant faces′ defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?14:
     
     A : Type
     B : Type
     a0 : A
     b0 : B
     a1 : A
     b1 : B
     a2 : Id A a0 a1
     b2 : Id B b0 b1
     u.0 ≔ (a0, b0) : prod A B
     u.1 ≔ (a1, b1) : prod A B
     u.2 ≔ (a2, b2) : prod⁽ᵉ⁾ (Id A) (Id B) (a0, b0) (a1, b1)
     ----------------------------------------------------------------------
     prod⁽ᵉ⁾ (Id A) (Id B) (a0, b0) (a1, b1)
  
   ￫ info[I0000]
   ￮ constant motive defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?15:
     
     A : Type
     B : Type
     u0 : prod A B
     u1 : prod A B
     g : bool → prod⁽ᵉ⁾ (Id A) (Id B) u0 u1
     a : Id A (u0 .fst) (u1 .fst)
     b : Id B (u0 .snd) (u1 .snd)
     ----------------------------------------------------------------------
     Id A (u0 .fst) (u1 .fst)
  
   ￫ info[I0000]
   ￮ constant alias defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?16:
     
     A : Type
     B : Type
     u.0 : prod A B
     u.1 : prod A B
     a : Id A (u.0 .fst) (u.1 .fst)
     b : Id B (u.0 .snd) (u.1 .snd)
     u.2 ≔ (a, b) : prod⁽ᵉ⁾ (Id A) (Id B) u.0 u.1
     v ≔ u.0 : prod A B
     ----------------------------------------------------------------------
     prod⁽ᵉ⁾ (Id B) (Id A) (u.0 .snd, u.0 .fst) (u.1 .snd, u.1 .fst)
  
   ￫ info[I0000]
   ￮ constant unit defined
  
   ￫ info[I0000]
   ￮ constant letrec_alias defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?17:
     
     A : Type
     B : Type
     x.0 : prod A B
     x.1 : prod A B
     x.2 : prod⁽ᵉ⁾ (Id A) (Id B) x.0 x.1
     w.1 : unit
     w.0 ≔ () : unit
     w.2 ≔ () : unit⁽ᵉ⁾ () w.1
     g ≔ letrec_alias._g : prod A B
     v ≔ x.0 : prod A B
     ----------------------------------------------------------------------
     prod A B
  
   ￫ error[E3002]
   ￮ file cubeholes.ny contains open holes
  
  [1]

  $ narya matchtuple.ny -e 'def e (A B : Type) (u : prod A B) : A ≔ match u [ (a, b) ⤇ a ]'
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def e (A B : Type) (u : prod A B) : A ≔ match u [ (a, b) ⤇ a ]
     ^ cube abstraction not allowed for zero-dimensional match
  
  [1]

  $ narya -v cube.ny -e 'def e (A B : Type) (d0 d1 : D A B) (d2 : Id (D A B) d0 d1) : Id B (sndD A B d0) (sndD A B d1) ≔ match d2 [ c. (a, b) ⤇ ? ]' 2>&1 | grep -v '^$' | tail -n 18
   ￮ constant e defined, containing 1 hole
   ￫ info[I3003]
   ￮ hole ?0:
     
     A : Type
     B : Type
     𝑥.0 : prod A B (not in scope)
     𝑥.1 : prod A B (not in scope)
     a : Id A (𝑥.0 .fst) (𝑥.1 .fst)
     b : Id B (𝑥.0 .snd) (𝑥.1 .snd)
     𝑥.2 ≔ (a, b) : prod⁽ᵉ⁾ (Id A) (Id B) 𝑥.0 𝑥.1 (not in scope)
     d0 ≔ c. 𝑥.0 : D A B
     d1 ≔ c. 𝑥.1 : D A B
     d2 ≔ c. (a, b) : D⁽ᵉ⁾ (Id A) (Id B) (c. 𝑥.0) (c. 𝑥.1)
     ----------------------------------------------------------------------
     Id B (𝑥.0 .snd) (𝑥.1 .snd)
   ￫ error[E3002]
   ￮ command-line exec string contains open holes

As for a datatype, a higher-dimensional split of a variable let-bound to a free variable splits that variable

  $ narya -v -e 'def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )' -e 'def e (A B : Type) (u0 u1 : prod A B) (u2 : Id (prod A B) u0 u1) : Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst) ≔ let v ≔ u2 in match v [ (a, b) ↦ (b, a) ]'
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant e defined
  

Higher-dimensional splits with window modalities and modal fields

  $ narya -v cubemodal.ny -e 'about swap' -e 'about idM' -e 'def holes (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Id (prod A B) u0 u1) : Id (prod B A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst) ≔ match u2 [ (a, b) ↦ ? ]'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant swap defined
  
   ￫ info[I0000]
   ￮ constant swap' defined
  
   ￫ info[I0000]
   ￮ constant swap_eta defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant idM defined
  
   ￫ info[I0000]
   ￮ constant idM_eta defined
  
   ￫ info[I0000]
   ￮ constant second defined
  
  A B u0 u1 u2 ↦ match (u2 :♭| _) [ (a, b) ↦ (b, a) ]
    : (A :♭| Type) (B :♭| Type) (u0 :♭| prod A B) (u1 :♭| prod A B)
      (u2 :♭| prod⁽ᵉ⁾ (Id A) (Id B) u0 u1)
      → prod⁽ᵉ⁾ (Id B) (Id A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst)
  
  u0 u1 u2 ↦ match u2 [ (p, q) ↦ (p, q) ]
    : (u0 : M) (u1 : M) (u2 : M⁽ᵉ⁾ u0 u1) → M⁽ᵉ⁾ u0 u1
  
   ￫ info[I0000]
   ￮ constant holes defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A :♭| Type
     B :♭| Type
     u0 :♭| prod A B
     u1 :♭| prod A B
     a :♭| Id A (u0 .fst) (u1 .fst)
     b :♭| Id B (u0 .snd) (u1 .snd)
     u2 ≔ (a, b) :♭| prod⁽ᵉ⁾ (Id A) (Id B) u0 u1
     ----------------------------------------------------------------------
     prod⁽ᵉ⁾ (Id B) (Id A) (u0 .snd, u0 .fst) (u1 .snd, u1 .fst)
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

  $ narya -v cubemodal.ny -e 'def mholes (u0 u1 : M) (u2 : Id M u0 u1) : Id M u0 u1 ≔ match u2 [ (p, q) ↦ ? ]'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant swap defined
  
   ￫ info[I0000]
   ￮ constant swap' defined
  
   ￫ info[I0000]
   ￮ constant swap_eta defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant idM defined
  
   ￫ info[I0000]
   ￮ constant idM_eta defined
  
   ￫ info[I0000]
   ￮ constant second defined
  
   ￫ info[I0000]
   ￮ constant mholes defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     u0 : M
     u1 : M
     p :♯| bool⁽ᵉ⁾ ((u0 :♭| _) .a) ((u1 :♭| _) .a)
     q : bool⁽ᵉ⁾ (u0 .b) (u1 .b)
     u2 ≔ (p, q) : M⁽ᵉ⁾ u0 u1
     ----------------------------------------------------------------------
     M⁽ᵉ⁾ u0 u1
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]
  $ narya -v cubemodal.ny -e 'def sw (A B :♭| Type) : (u :♭| prod A B) → prod B A ≔ u ↦ (u .snd, u .fst)' -e 'def flat (A B :♭| Type) : Id ((u :♭| prod A B) → prod B A) (sw A B) (sw A B) ≔ u ⤇ match u.2 [ (a, b) ↦ ? ]'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ spatial
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant swap defined
  
   ￫ info[I0000]
   ￮ constant swap' defined
  
   ￫ info[I0000]
   ￮ constant swap_eta defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant idM defined
  
   ￫ info[I0000]
   ￮ constant idM_eta defined
  
   ￫ info[I0000]
   ￮ constant second defined
  
   ￫ info[I0000]
   ￮ constant sw defined
  
   ￫ info[I0000]
   ￮ constant flat defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A :♭| Type
     B :♭| Type
     u.0 :♭| prod A B
     u.1 :♭| prod A B
     a :♭| Id A (u.0 .fst) (u.1 .fst)
     b :♭| Id B (u.0 .snd) (u.1 .snd)
     u.2 ≔ (a, b) :♭| prod⁽ᵉ⁾ (Id A) (Id B) u.0 u.1
     ----------------------------------------------------------------------
     prod⁽ᵉ⁾ (Id B) (Id A) (sw A B u.0) (sw A B u.1)
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

A modal face is let-bound to a face of the rebinding cube through a key, and a let-binding inside the bound term of a let rec comes after the alias of the let rec's variable, which mustn't shift the level of the variable that it is bound to.

  $ narya -v cubemodal.ny -e 'def unit : Type ≔ sig ()' -e 'def t (A B :♭| Type) : Id ((x :♭| prod A B) → (w :♭| unit) → prod A B) (x w ↦ x) (x w ↦ x) ≔ x ⤇ w ⤇ match w.2 [ () ↦ match w.0 [ () ↦ let rec g : prod A B ≔ (let v :♭| prod A B ≔ x.0 in ?) in x.2 ] ]' 2>&1 | grep -v '^ *$' | tail -n 16
   ￫ info[I3003]
   ￮ hole ?0:
     A :♭| Type
     B :♭| Type
     x.0 :♭| prod A B
     x.1 :♭| prod A B
     x.2 :♭| prod⁽ᵉ⁾ (Id A) (Id B) x.0 x.1
     w.1 :♭| unit
     w.0 ≔ () :♭| unit
     w.2 ≔ () :♭| unit⁽ᵉ⁾ () w.1
     g ≔ t._g : prod A B
     v ≔ x.0 :♭| prod A B
     ----------------------------------------------------------------------
     prod A B
   ￫ error[E3002]
   ￮ command-line exec string contains open holes

A higher-dimensional split under a nonparametric window modality

  $ narya -v discretewindow.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 2, modal ≔ spatial (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant f defined
  
  A B u0 u1 u2 ↦ match (u2 :♭| _) [ (a, b) ↦ a ]
    : (A :♭| Type) (B :♭| Type) (u0 :♭| prod A B) (u1 :♭| prod A B)
      (u2 :♭| prod⁽ᵖ⁾ (Br A) (Br B) u0 u1)
      → Br A (u0 .fst) (u1 .fst)
  
   ￫ info[I0000]
   ￮ constant f_eq defined
  
   ￫ info[I0000]
   ￮ constant rel_f defined
  
   ￫ info[I0000]
   ￮ constant motive defined
  

  $ narya -v discretewindow.ny -e 'def hole (A B :♭| Type) (u0 u1 :♭| prod A B) (u2 :♭| Br (prod A B) u0 u1) : Br A (u0 .fst) (u1 .fst) ≔ match u2 [ (a, b) ↦ ? ]' 2>&1 | sed -n '/hole ?0/,/^$/p'
   ￮ hole ?0:
     
     A :♭| Type
     B :♭| Type
     u0 :♭| prod A B
     u1 :♭| prod A B
     a :♭| Br A (u0 .fst) (u1 .fst)
     b :♭| Br B (u0 .snd) (u1 .snd)
     u2 ≔ (a, b) :♭| prod⁽ᵖ⁾ (Br A) (Br B) u0 u1
     ----------------------------------------------------------------------
     Br A (u0 .fst) (u1 .fst)
  

  $ narya -v discretewindow0.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 0, modal ≔ spatial (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant prod defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant f defined
  
  A B u ↦ match (u :♭| _) [ (a, b) ↦ a ]
    : (A :♭| Type) (B :♭| Type) (u :♭| prod⁽ᵖ⁾ (Br A) (Br B) .) → Br A .
  
   ￫ info[I0000]
   ￮ constant f_eq defined
  
   ￫ info[I0000]
   ￮ constant rel_f defined
  

A field whose modality has a nonparametric right adjoint, which its left adjoint makes disappear at positive dimensions

  $ for th in ambiflector:♮ ambiflection:△□ tconn:△◇ gwpt:△◇; do
  >   sed "s/MODALITY/${th#*:}/;s/THEORY/${th%:*}/" rightadjoint.in >rightadjoint.ny
  >   echo "== ${th%:*}"
  >   narya rightadjoint.ny && echo OK
  >   narya -v rightadjoint.ny -e 'def holes (u0 : M) (u1 : Br M u0) : Br M u0 ≔ match u0 [ (p, q) ↦ match u1 [ (., q1) ↦ ? ] ]' 2>&1 | grep -v '^$' | tail -n 11
  > done
  == ambiflector
  OK
   ￮ hole ?0:
     
     p :♮| bool
     q : bool
     u0 ≔ (p, q) : M
     q1 : bool⁽ᵖ⁾ q
     u1 ≔ (b ≔ q1) : M⁽ᵖ⁾ (p, q)
     ----------------------------------------------------------------------
     M⁽ᵖ⁾ (p, q)
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  == ambiflection
  OK
   ￮ hole ?0:
     
     p :△□| bool
     q : bool
     u0 ≔ (p, q) : M
     q1 : bool⁽ᵖ⁾ q
     u1 ≔ (b ≔ q1) : M⁽ᵖ⁾ (p, q)
     ----------------------------------------------------------------------
     M⁽ᵖ⁾ (p, q)
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  == tconn
  OK
   ￮ hole ?0:
     
     p :△□| bool
     q : bool
     u0 ≔ (p, q) : M
     q1 : bool⁽ᵖ⁾ q
     u1 ≔ (b ≔ q1) : M⁽ᵖ⁾ (p, q)
     ----------------------------------------------------------------------
     M⁽ᵖ⁾ (p, q)
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  == gwpt
  OK
   ￮ hole ?0:
     
     p :∇□| bool
     q : bool
     u0 ≔ (p, q) : M
     q1 : bool⁽ᵖ⁾ q
     u1 ≔ (b ≔ q1) : M⁽ᵖ⁾ (p, q)
     ----------------------------------------------------------------------
     M⁽ᵖ⁾ (p, q)
   ￫ error[E3002]
   ￮ command-line exec string contains open holes

A modal field that disappears at the dimension of a split must be omitted from its pattern or given as a dot, as for a tuple

  $ narya -v cubediscrete.ny -e 'def holes (u0 u1 : M) (u2 : Br M u0 u1) : Br M u0 u1 ≔ match u2 [ (., q) ↦ ? ]'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 2, modal ≔ spatial (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant M defined
  
   ￫ info[I0000]
   ￮ constant idM defined
  
   ￫ info[I0000]
   ￮ constant idM_eta defined
  
   ￫ info[I0000]
   ￮ constant nested defined
  
   ￫ info[I0000]
   ￮ constant nested_eta defined
  
   ￫ info[I0000]
   ￮ constant second defined
  
   ￫ info[I0001]
   ￮ axiom w0 assumed
  
   ￫ info[I0001]
   ￮ axiom w1 assumed
  
   ￫ info[I0001]
   ￮ axiom w2 assumed
  
   ￫ info[I0000]
   ￮ constant second_refl defined
  
   ￫ info[I0000]
   ￮ constant idM_refl defined
  
   ￫ info[I0000]
   ￮ constant holes defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     u0 : M
     u1 : M
     q : bool⁽ᵖ⁾ (u0 .b) (u1 .b)
     u2 ≔ (b ≔ q) : M⁽ᵖ⁾ u0 u1
     ----------------------------------------------------------------------
     M⁽ᵖ⁾ u0 u1
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

  $ narya cubediscrete.ny -e 'def e (u0 u1 : M) (u2 : Br M u0 u1) : Br bool (u0 .b) (u1 .b) ≔ match u2 [ (p, q) ↦ q ]'
   ￫ error[E1714]
   ￭ command-line exec string
   1 | def e (u0 u1 : M) (u2 : Br M u0 u1) : Br bool (u0 .b) (u1 .b) ≔ match u2 [ (p, q) ↦ q ]
     ^ unlabeled component assigned to field a, which doesn't exist at this dimension since its modality ♭ is discrete there: write '.' in its place, or label the following components
  
  [1]

  $ narya cubediscrete.ny -e 'def e (u0 u1 : M) (u2 : Br M u0 u1) : Br M u0 u1 ≔ match u2 [ (a ≔ p, b ≔ q) ↦ (b ≔ q) ]'
   ￫ error[E1714]
   ￭ command-line exec string
   1 | def e (u0 u1 : M) (u2 : Br M u0 u1) : Br M u0 u1 ≔ match u2 [ (a ≔ p, b ≔ q) ↦ (b ≔ q) ]
     ^ field a must be omitted or given as '.' at this dimension: its modality ♭ is discrete there
  
  [1]

  $ narya cubediscrete.ny -e 'about idM' -e 'echo rel (idM w0 w1 w2)' -e 'echo rel ((true., true.) : M)'
  u0 u1 u2 ↦ match u2 [ (b ≔ q) ↦ (b ≔ q) ]
    : (u0 : M) (u1 : M) (u2 : M⁽ᵖ⁾ u0 u1) → M⁽ᵖ⁾ u0 u1
  
  rel idM (rel w0) (rel w1) (rel w2)
    : M⁽ᵖᵖ⁾ (rel w0) (rel w1) (idM w0 w1 w2) (idM w0 w1 w2)
  
  (b ≔ true.)
    : M⁽ᵖ⁾ (true., true.) (true., true.)
  

Higher-dimensional splits of Gel-like record types

  $ narya -v cubegel.ny -e 'about ungel' -e 'def holes (A B : Type) (R : A → B → Type) (a0 a1 : A) (a2 : Br A a0 a1) (b0 b1 : B) (b2 : Br B b0 b1) (g0 : Gel A B R a0 b0) (g1 : Gel A B R a1 b1) (g2 : rel (Gel A B R) a2 b2 g0 g1) : rel R a2 b2 (g0 .ungel) (g1 .ungel) ≔ match g2 [ (r,) ↦ ? ]'
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0000]
   ￮ constant Gel defined
  
   ￫ info[I0000]
   ￮ constant ungel defined
  
   ￫ info[I0000]
   ￮ constant ungel_eta defined
  
   ￫ info[I0000]
   ￮ constant ungel_motive defined
  
   ￫ info[I0000]
   ￮ constant ungel_motive_eta defined
  
  A B R a0 a1 a2 b0 b1 b2 g0 g1 g2 ↦ match g2 [ (_ ≔ r) ↦ r ]
    : (A : Type) (B : Type) (R : A → B → Type) (a0 : A) (a1 : A)
      (a2 : Br A a0 a1) (b0 : B) (b1 : B) (b2 : Br B b0 b1)
      (g0 : Gel A B R a0 b0) (g1 : Gel A B R a1 b1)
      (g2 : Gel⁽ᵖ⁾ (Br A) (Br B) (Br R) a2 b2 g0 g1)
      → Br R a2 b2 (g0 .ungel) (g1 .ungel)
  
   ￫ info[I0000]
   ￮ constant holes defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     A : Type
     B : Type
     R : A → B → Type
     a0 : A
     a1 : A
     a2 : Br A a0 a1
     b0 : B
     b1 : B
     b2 : Br B b0 b1
     g0 : Gel A B R a0 b0
     g1 : Gel A B R a1 b1
     r : Br R a2 b2 (g0 .ungel) (g1 .ungel)
     g2 ≔ (_ ≔ r) : Gel⁽ᵖ⁾ (Br A) (Br B) (Br R) a2 b2 g0 g1
     ----------------------------------------------------------------------
     Br R a2 b2 (g0 .ungel) (g1 .ungel)
  
   ￫ error[E3002]
   ￮ command-line exec string contains open holes
  
  [1]

Splitting a face of a cube variable rebinds the faces of its boundary in the same cube

  $ narya -v cubegelcube.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0000]
   ￮ constant Gel defined
  
   ￫ info[I0001]
   ￮ axiom P assumed
  
   ￫ info[I0000]
   ￮ constant T defined
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom R assumed
  
   ￫ info[I0001]
   ￮ axiom f0 assumed
  
   ￫ info[I0001]
   ￮ axiom f1 assumed
  
   ￫ info[I0000]
   ￮ constant hole defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     x.0 : A
     x.1 : B
     r : R x.0 x.1
     x.2 ≔ (ungel ≔ r) : Gel A B R x.0 x.1
     ----------------------------------------------------------------------
     Br P (Gel A B R) {x.0} {x.1} (ungel ≔ r) (f0 x.0) (f1 x.1)
  
   ￫ info[I0001]
   ￮ axiom h assumed
  
   ￫ info[I0000]
   ￮ constant cube defined
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0001]
   ￮ axiom r assumed
  
  h a b r
    : Br P (Gel A B R) {a} {b} (ungel ≔ r) (f0 a) (f1 b)
  
   ￫ info[I0000]
   ￮ constant square defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     g : {x₀ : A} {x₁ : B} (x₂ : Gel A B R x₀ x₁)
         →⁽ᵖ⁾ Br P (Gel A B R) x₂ (f0 x₀) (f1 x₁)
     x.00 : A
     x.01 : A
     x.02 : Br A x.00 x.01
     x.10 : B
     x.11 : B
     x.12 : Br B x.10 x.11
     x.20 : Gel A B R x.00 x.10
     x.21 : Gel A B R x.01 x.11
     r : Br R x.02 x.12 (x.20 .ungel) (x.21 .ungel)
     x.22 ≔ (_ ≔ r) : Gel⁽ᵖ⁾ (Br A) (Br B) (Br R) x.02 x.12 x.20 x.21
     ----------------------------------------------------------------------
     P⁽ᵖᵖ⁾ (Gel⁽ᵖ⁾ (Br A) (Br B) (Br R)) {x.00} {x.01} {x.02} {x.10} {x.11} {x.12}
       {x.20} {x.21} (_ ≔ r) (rel f0 x.02) (rel f1 x.12) (g x.20) (g x.21)
  
   ￫ info[I0000]
   ￮ constant edge defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?2:
     
     g : {x₀ : A} {x₁ : B} (x₂ : Gel A B R x₀ x₁)
         →⁽ᵖ⁾ Br P (Gel A B R) x₂ (f0 x₀) (f1 x₁)
     x.00 : A
     x.10 : B
     r : R x.00 x.10
     x.01 : A
     x.02 : Br A x.00 x.01
     x.11 : B
     x.12 : Br B x.10 x.11
     x.20 ≔ (_ ≔ r) : Gel A B R x.00 x.10
     x.21 : Gel A B R x.01 x.11
     x.22 : Gel⁽ᵖ⁾ (Br A) (Br B) (Br R) x.02 x.12 (_ ≔ r) x.21
     ----------------------------------------------------------------------
     P⁽ᵖᵖ⁾ (Gel⁽ᵖ⁾ (Br A) (Br B) (Br R)) x.22 (rel f0 x.02) (rel f1 x.12)
       (g {x.00} {x.10} (_ ≔ r)) (g x.21)
  
   ￫ info[I0000]
   ￮ constant edges defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?3:
     
     g : {x₀ : A} {x₁ : B} (x₂ : Gel A B R x₀ x₁)
         →⁽ᵖ⁾ Br P (Gel A B R) x₂ (f0 x₀) (f1 x₁)
     x.00 : A
     x.10 : B
     r0 : R x.00 x.10
     x.01 : A
     x.11 : B
     r1 : R x.01 x.11
     x.02 : Br A x.00 x.01
     x.12 : Br B x.10 x.11
     r2 : Br R x.02 x.12 r0 r1
     x.20 ≔ (_ ≔ r0) : Gel A B R x.00 x.10
     x.21 ≔ (_ ≔ r1) : Gel A B R x.01 x.11
     x.22 ≔ (_ ≔ r2) : Gel⁽ᵖ⁾ (Br A) (Br B) (Br R) x.02 x.12 (_ ≔ r0) (_ ≔ r1)
     ----------------------------------------------------------------------
     P⁽ᵖᵖ⁾ (Gel⁽ᵖ⁾ (Br A) (Br B) (Br R)) {x.00} {x.01} {x.02} {x.10} {x.11} {x.12}
       {(_ ≔ r0)} {(_ ≔ r1)} (_ ≔ r2) (rel f0 x.02) (rel f1 x.12)
       (g {x.00} {x.10} (_ ≔ r0)) (g {x.01} {x.11} (_ ≔ r1))
  
   ￫ info[I0000]
   ￮ constant bool defined
  
   ￫ info[I0000]
   ￮ constant U defined
  
   ￫ info[I0000]
   ￮ constant later defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?4:
     
     R : bool → bool → Type
     x.1 : bool
     s : R true. x.1
     x.0 ≔ true. : bool
     x.2 ≔ (ungel ≔ s) : Gel bool bool R true. x.1
     ----------------------------------------------------------------------
     Gel bool bool R true. x.1
  
   ￫ info[I3003]
   ￮ hole ?5:
     
     R : bool → bool → Type
     x.1 : bool
     s : R false. x.1
     x.0 ≔ false. : bool
     x.2 ≔ (ungel ≔ s) : Gel bool bool R false. x.1
     ----------------------------------------------------------------------
     Gel bool bool R false. x.1
  
   ￫ info[I0000]
   ￮ constant shadowed defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?6:
     
     x′.0 : A (not in scope)
     x′.1 : B (not in scope)
     r : R x′.0 x′.1
     x′.2 ≔ (ungel ≔ r) : Gel A B R x′.0 x′.1 (not in scope)
     x ≔ A : Type
     ----------------------------------------------------------------------
     Br P (Gel A B R) {x′.0} {x′.1} (ungel ≔ r) (f0 x′.0) (f1 x′.1)
  
   ￫ info[I0000]
   ￮ constant degenerated defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?7:
     
     x.00 : A
     x.01 : A
     x.02 : Br A x.00 x.01
     x.10 : B
     x.11 : B
     x.12 : Br B x.10 x.11
     r.0 : R x.00 x.10
     r.1 : R x.01 x.11
     r.2 : Br R x.02 x.12 r.0 r.1
     x.20 ≔ (ungel ≔ r.0) : Gel A B R x.00 x.10
     x.21 ≔ (ungel ≔ r.1) : Gel A B R x.01 x.11
     x.22 ≔ (ungel ≔ r.2)
       : Gel⁽ᵖ⁾ (Br A) (Br B) (Br R) x.02 x.12 (ungel ≔ r.0) (ungel ≔ r.1)
     y.0 : let only ⋯ in degenerated._C
     y.1 : let only ⋯ in degenerated._C
     y.2 : (let⁽ᵖ⁾ only ⋯ in degenerated._C) y.0 y.1
     ----------------------------------------------------------------------
     Type
  
   ￫ error[E3002]
   ￮ file cubegelcube.ny contains open holes
  
  [1]

Nor can a zero-dimensional element of a Gel-like record type be split with ⤇

  $ narya cubegel.ny -e 'def e (A B : Type) (R : A → B → Type) (a : A) (b : B) (g : Gel A B R a b) : R a b ≔ match g [ (r,) ⤇ r ]'
   ￫ error[E0508]
   ￭ command-line exec string
   1 | def e (A B : Type) (R : A → B → Type) (a : A) (b : B) (g : Gel A B R a b) : R a b ≔ match g [ (r,) ⤇ r ]
     ^ cube abstraction not allowed for zero-dimensional match
  
  [1]
