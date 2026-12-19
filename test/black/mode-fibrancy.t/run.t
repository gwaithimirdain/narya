Fibrancy at every mode of a mode theory.  The bootstrap is checked separately at each mode, with its constants at each mode prefixed by the name of the mode (Type too), so that transport and lifting along e compute in types at every mode.  Without added directions it is precompiled, for each number of modes:

  $ narya tconn.ny
  X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst)
    : Id X x' x
  
  X⁽ᵉᵉ⁾ e (refl x) .liftr (s .fst)
    : X⁽ᵉᵉ⁾ e (refl x) (s .fst) (X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst))
  
  (Id P e ⇒ Id Q e) .trr
    : (P x → Q x) → P x' → Q x'
  
  (_ ≔ Id R e (refl x) .trr (g .unglue))
    : Disc.glue X X R Re x' x
  
  Disc.glue
    : (A : Disc) (B : Disc) (R : A → B → Disc) (Rb : Disc.isBisim A B R)
      → Disc⁽ᵉ⁾ A B
  
  Type.glue
    : (A : Type) (B : Type) (R : A → B → Type) (Rb : Type.isBisim A B R)
      → Type⁽ᵉ⁾ A B
  

  $ narya renamed.ny
  (_ ≔ Id R e (refl x) .trr (g .unglue))
    : Crisp.glue X X R Re x' x
  
  Crisp.glue
    : (A : Crisp) (B : Crisp) (R : A → B → Crisp) (Rb : Crisp.isBisim A B R)
      → Crisp⁽ᵉ⁾ A B
  
  U.glue
    : (A : U) (B : U) (R : A → B → U) (Rb : U.isBisim A B R) → U⁽ᵉ⁾ A B
  

  $ narya functor.ny
  X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst)
    : Id X x' x
  
  Y⁽ᵉᵉ⁾ d (refl y) .trr (t .fst)
    : Id Y y' y
  
  DomType.glue
    : (A : DomType) (B : DomType) (R : A → B → DomType)
      (Rb : DomType.isBisim A B R)
      → DomType⁽ᵉ⁾ A B
  
  CodType.glue
    : (A : CodType) (B : CodType) (R : A → B → CodType)
      (Rb : CodType.isBisim A B R)
      → CodType⁽ᵉ⁾ A B
  

A precompiled bootstrap only depends on the number of modes, so it applies to a mode theory with other names for them, and its constants are renamed accordingly:

  $ narya guarded.ny
  X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst)
    : Id X x' x
  
  Timed.glue
    : (A : Timed) (B : Timed) (R : A → B → Timed) (Rb : Timed.isBisim A B R)
      → Timed⁽ᵉ⁾ A B
  

A mode that is discrete for a direction of parametricity, like Disc in display type theory, has fibrancy, but no 'id' field for that direction:

  $ narya dtt.ny
  X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst)
    : Id X x' x
  
  X⁽ᵉᵉ⁾ e (refl x) .liftr (s .fst)
    : X⁽ᵉᵉ⁾ e (refl x) (s .fst) (X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst))
  
  (_ ≔ Id R e (refl x) .trr (g .unglue))
    : Disc.glue X X R Re x' x
  

  $ narya dtt-bisim.ny
   ￫ error[E1402]
   ￭ $TESTCASE_ROOT/dtt-bisim.ny
   3 | def idT (A : Type) : Type.isBisim A A (x y ↦ Id A x y) ≔ [
   4 | | .trr ↦ a ↦ a
   5 | | .liftr ↦ a ↦ refl a
   6 | | .trl ↦ b ↦ b
   7 | | .liftl ↦ b ↦ refl b
   8 | | .ide.e ↦ a0 b0 r0 a1 b1 r1 ↦ ? ]
     ^ codata method 'idd.d' missing in comatch
  
   ￫ error[E1403]
   ￭ $TESTCASE_ROOT/dtt-bisim.ny
   16 | | .idd.d ↦ a0 b0 r0 ↦ ? ]
      ^ method 'idd.d' in comatch doesn't occur in codata type
  
  [1]

With an added direction with its usual letter (w for arity 0, p for arities 1 and 2), it is also precompiled for one mode and for two modes, which depends on which modes are discrete for the direction:

  $ narya functor-discrete.ny
  P⁽ᵖᵉ⁾ e2 f0 (refl u1) .trr u2
    : Br P x2' u0' u1
  
  D⁽ᵉᵉ⁾ ed (refl d) .trr (s .fst)
    : Id D d' d
  
  DomType.isBisim
    : (A : DomType) (B : DomType) (R : A → B → DomType) → DomType
  
  CodType.isBisim
    : (A : CodType) (B : CodType) (R : A → B → CodType) → CodType
  

Otherwise it is generated at startup:

  $ narya param.ny
  P⁽𐞥ᵉ⁾ e2 f0 (refl u1) .trr u2
    : Br P x2' u0' u1
  
  P⁽𐞥ᵉ⁾ e2 f0 (refl u1) .liftr u2
    : P⁽𐞥ᵉ⁾ e2 f0 (refl u1) u2 (P⁽𐞥ᵉ⁾ e2 f0 (refl u1) .trr u2)
  
