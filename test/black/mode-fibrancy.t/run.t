Fibrancy at every mode of a mode theory.  The bootstrap is checked separately at each mode, with its constants at each mode prefixed by the name of the mode (Type too), so that transport and lifting along e compute in types at every mode.  Without added directions it is precompiled, for each number of modes:

  $ narya tconn.ny
  X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst)
    : Id X x' x
  
  X⁽ᵉᵉ⁾ e (refl x) .liftr (s .fst)
    : X⁽ᵉᵉ⁾ e (refl x) (s .fst) (X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst))
  
  (Id P e ⇒ Id Q e) .trr
    : (P x → Q x) → P x' → Q x'
  
  (_ ≔ Id R e (refl x) .trr (g .unglue))
    : Disc.glue X X R trr liftr utrr uliftr trl liftl utrl uliftl x' x
  
  Disc.glue
    : (A : Disc) (B : Disc) (R : A → B → Disc) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → Disc⁽ᵉ⁾ A B
  
  Type.glue
    : (A : Type) (B : Type) (R : A → B → Type) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → Type⁽ᵉ⁾ A B
  

  $ narya renamed.ny
  (_ ≔ Id R e (refl x) .trr (g .unglue))
    : Crisp.glue X X R trr liftr utrr uliftr trl liftl utrl uliftl x' x
  
  Crisp.glue
    : (A : Crisp) (B : Crisp) (R : A → B → Crisp) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → Crisp⁽ᵉ⁾ A B
  
  U.glue
    : (A : U) (B : U) (R : A → B → U) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → U⁽ᵉ⁾ A B
  

  $ narya functor.ny
  X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst)
    : Id X x' x
  
  Y⁽ᵉᵉ⁾ d (refl y) .trr (t .fst)
    : Id Y y' y
  
  DomType.glue
    : (A : DomType) (B : DomType) (R : A → B → DomType) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → DomType⁽ᵉ⁾ A B
  
  CodType.glue
    : (A : CodType) (B : CodType) (R : A → B → CodType) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → CodType⁽ᵉ⁾ A B
  

A precompiled bootstrap only depends on the number of modes, so it applies to a mode theory with other names for them, and its constants are renamed accordingly:

  $ narya guarded.ny
  X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst)
    : Id X x' x
  
  Timed.glue
    : (A : Timed) (B : Timed) (R : A → B → Timed) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → Timed⁽ᵉ⁾ A B
  

A mode that is discrete for a direction of parametricity, like Disc in display type theory, has fibrancy, but not for instantiations in that direction:

  $ narya dtt.ny
  X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst)
    : Id X x' x
  
  X⁽ᵉᵉ⁾ e (refl x) .liftr (s .fst)
    : X⁽ᵉᵉ⁾ e (refl x) (s .fst) (X⁽ᵉᵉ⁾ e (refl x) .trr (s .fst))
  
  (_ ≔ Id R e (refl x) .trr (g .unglue))
    : Disc.glue X X R trr liftr utrr uliftr trl liftl utrl uliftl x' x
  

With an added direction of arity at most 2 (and any letter), it is also precompiled for one mode and for two modes, which depends on which modes are discrete for the direction:

  $ narya functor-discrete.ny
  P⁽ᵖᵉ⁾ e2 f0 (refl u1) .trr u2
    : Br P x2' u0' u1
  
  D⁽ᵉᵉ⁾ ed (refl d) .trr (s .fst)
    : Id D d' d
  
  DomType.glue
    : (A : DomType) (B : DomType) (R : A → B → DomType) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → DomType⁽ᵉ⁾ A B
  
  CodType.glue
    : (A : CodType) (B : CodType) (R : A → B → CodType) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → CodType⁽ᵉ⁾ A B
  

  $ narya param.ny
  P⁽𐞥ᵉ⁾ e2 f0 (refl u1) .trr u2
    : Br P x2' u0' u1
  
  P⁽𐞥ᵉ⁾ e2 f0 (refl u1) .liftr u2
    : P⁽𐞥ᵉ⁾ e2 f0 (refl u1) u2 (P⁽𐞥ᵉ⁾ e2 f0 (refl u1) .trr u2)
  

Otherwise it is generated at startup:

  $ narya param3.ny
  P⁽𐞥ᵉ⁾ e3 f0 (refl u1) (refl u2) .trr u3
    : Br P x3' u0' u1 u2
  
  P⁽𐞥ᵉ⁾ e3 f0 (refl u1) (refl u2) .liftr u3
    : P⁽𐞥ᵉ⁾ e3 f0 (refl u1) (refl u2) u3
        (P⁽𐞥ᵉ⁾ e3 f0 (refl u1) (refl u2) .trr u3)
  
