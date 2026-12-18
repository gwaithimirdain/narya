Fibrancy at every mode of a mode theory.  The bootstrap is checked separately at each mode, with its constants at each mode prefixed by the name of the mode (Type too), so that transport and lifting along e compute in types at every mode.  (Not yet for modes that are discrete for some direction of parametricity.)  For the common mode theories it is precompiled:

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
  

For others it is generated at startup:

  $ narya guarded.ny
  X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst)
    : Id X x' x
  
  Timed.glue
    : (A : Timed) (B : Timed) (R : A → B → Timed) (Rb : Timed.isBisim A B R)
      → Timed⁽ᵉ⁾ A B
  

  $ narya param.ny
  P⁽ᵖᵉ⁾ e2 f0 (refl u1) .trr u2
    : Br P x2' u0' u1
  
  P⁽ᵖᵉ⁾ e2 f0 (refl u1) .liftr u2
    : P⁽ᵖᵉ⁾ e2 f0 (refl u1) u2 (P⁽ᵖᵉ⁾ e2 f0 (refl u1) .trr u2)
  
