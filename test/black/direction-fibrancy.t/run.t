Fibrancy in added directions of parametricity.  The bootstrap of a theory with added directions gives their instantiated types fibrancy along e (an 'id' field for each direction), so that transport and lifting along e compute in them.  For common theories it is precompiled, as for one added internal direction p of arity at most 2; the 'id' fields are named after the letter of the direction, so with another letter, such as q here, it is generated at startup (see below):

  $ narya nullary.ny
  A⁽𐞥ᵉ⁾ . .trr (b .fst)
    : Qr A .
  
  A⁽𐞥ᵉ⁾ . .liftr (b .snd)
    : A⁽𐞥ᵉ⁾ . (b .snd) (A⁽𐞥ᵉ⁾ . .trr (b .snd))
  
  A⁽𐞥ᵉ⁾ . .trl (A⁽𐞥ᵉ⁾ . .trr (b .fst))
    : Qr A .
  
  a ⤇ A⁽𐞥ᵉ⁾ . .trr (g (C⁽𐞥ᵉ⁾ et⁽𐞥¹⁾ . .trl a.0))
    : (x₀ : Qr C (qrel t') .) →⁽𐞥⁾ Qr A .
  
  A⁽ᵉ𐞥ᵉ⁾ (e⁽𐞥¹⁾ .fst) (e⁽𐞥¹⁾ .fst) . .trr (h .fst)
    : A⁽ᵉ𐞥⁾ (qrel v' .fst) (qrel v' .fst) .
  

  $ narya unary.ny
  A⁽𐞥ᵉ⁾ (e .fst) .trr (b .fst)
    : Qr A (v' .fst)
  
  A⁽𐞥ᵉ⁾ (e .snd) .liftr (b .snd)
    : A⁽𐞥ᵉ⁾ (e .snd) (b .snd) (A⁽𐞥ᵉ⁾ (e .snd) .trr (b .snd))
  
  A⁽𐞥ᵉ⁾ (e .fst) .trl (A⁽𐞥ᵉ⁾ (e .fst) .trr (b .fst))
    : Qr A (v .fst)
  
  a ⤇
  A⁽𐞥ᵉ⁾ (refl v .fst) .trr (g (C⁽𐞥ᵉ⁾ et⁽𐞥¹⁾ (Id C et .liftl a.0) .trl a.1))
    : {x₀ : C t'} (x₁ : Qr C (qrel t') x₀) →⁽𐞥⁾ Qr A (v .fst)
  
  A⁽ᵉ𐞥ᵉ⁾ (e⁽𐞥¹⁾ .fst) (e⁽𐞥¹⁾ .fst) (e⁽ᵉ¹⁾ .fst) .trr (h .fst)
    : A⁽ᵉ𐞥⁾ (qrel v' .fst) (qrel v' .fst) (refl v' .fst)
  
  A⁽𐞥ᵉᵉ⁾ (e⁽ᵉ¹⁾ .fst) (f0 .fst) (f1 .fst) .trr (c .fst)
    : A⁽𐞥ᵉ⁾ (refl v' .fst) (b' .fst) (b1' .fst)
  
  A⁽𐞥ᵉᵉ⁾ (e⁽ᵉ¹⁾ .snd) (f0 .snd) (f1 .snd) .liftr (c .snd)
    : A⁽𐞥ᵉᵉ⁾ (e⁽ᵉ¹⁾ .snd) (f0 .snd) (f1 .snd) (c .snd)
        (A⁽𐞥ᵉᵉ⁾ (e⁽ᵉ¹⁾ .snd) (f0 .snd) (f1 .snd) .trr (c .snd))
  

  $ narya binary.ny
  A⁽𐞥ᵉ⁾ (e .fst) (refl u1 .fst) .trr (b .fst)
    : Qr A (v' .fst) (u1 .fst)
  
  A⁽𐞥ᵉ⁾ (e .snd) (refl u1 .snd) .liftr (b .snd)
    : A⁽𐞥ᵉ⁾ (e .snd) (refl u1 .snd) (b .snd)
        (A⁽𐞥ᵉ⁾ (e .snd) (refl u1 .snd) .trr (b .snd))
  
  A⁽𐞥ᵉ⁾ (e .fst) (refl u1 .fst)
    .trl (A⁽𐞥ᵉ⁾ (e .fst) (refl u1 .fst) .trr (b .fst))
    : Qr A (v .fst) (u1 .fst)
  
  a ⤇
  A⁽𐞥ᵉ⁾ (refl v .fst) (refl u1 .fst)
  .trr (g (C⁽𐞥ᵉ⁾ et⁽𐞥¹⁾ (Id C et .liftl a.0) (Id C et .liftl a.1) .trl a.2))
    : {x₀ : C t'} {x₁ : C t'} (x₂ : Qr C (qrel t') x₀ x₁)
      →⁽𐞥⁾ Qr A (v .fst) (u1 .fst)
  
  A⁽ᵉ𐞥ᵉ⁾ (e⁽𐞥¹⁾ .fst) (e⁽𐞥¹⁾ .fst) (e⁽ᵉ¹⁾ .fst) (e⁽ᵉ¹⁾ .fst) .trr (h .fst)
    : A⁽ᵉ𐞥⁾ (qrel v' .fst) (qrel v' .fst) (refl v' .fst) (refl v' .fst)
  

  $ narya glue.ny
  R⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾ b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) .trr (s .unglue)
    : Qr R (qrel a') (qrel b) (r' .unglue) (r1' .unglue)
  
  R⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾ b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) .liftr (s .unglue)
    : R⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾ b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) (s .unglue)
        (R⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾ b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) .trr (s .unglue))
  

Display type theory, with a single external direction d, has a template compiled in its mode theory.

  $ narya dtt.ny
  A⁽ᵈᵉ⁾ (e .fst) .trr (b .fst)
    : A⁽ᵈ⁾ (v' .fst)
  
  A⁽ᵈᵉ⁾ (e .snd) .liftr (b .snd)
    : A⁽ᵈᵉ⁾ (e .snd) (b .snd) (A⁽ᵈᵉ⁾ (e .snd) .trr (b .snd))
  
  A⁽ᵈᵉ⁾ (e .fst) .trl (A⁽ᵈᵉ⁾ (e .fst) .trr (b .fst))
    : A⁽ᵈ⁾ (v .fst)
  
  a ⤇
  A⁽ᵈᵉ⁾ (ef (Id C et .liftl a.0))
  .trr (g (C⁽ᵈᵉ⁾ etd (Id C et .liftl a.0) .trl a.1))
    : {x₀ : C t'} (x₁ : C⁽ᵈ⁾ td' x₀) →⁽ᵈ⁾ A⁽ᵈ⁾ (f' x₀)
  
  A⁽ᵈᵉ⁾ (ef (Id C et .liftl c))
    .trr (g (C⁽ᵈᵉ⁾ etd (Id C et .liftl c) .trl cd))
    : A⁽ᵈ⁾ (f' c)
  
  A⁽ᵉᵈᵉ⁾ (eb .fst) (eb .fst) (e⁽ᵉ¹⁾ .fst) .trr (h .fst)
    : A⁽ᵉᵈ⁾ (b' .fst) (b' .fst) (refl v' .fst)
  
  A⁽ᵈᵉᵉ⁾ (e⁽ᵉ¹⁾ .fst) (f0 .fst) (f1 .fst) .trr (cc .fst)
    : A⁽ᵈᵉ⁾ (refl v' .fst) (b' .fst) (b1' .fst)
  

  $ narya dtt-glue.ny
  R⁽ᵈᵉ⁾ ead b⁽ᵈᵉ⁾ (er .unglue) .trr (s .unglue)
    : R⁽ᵈ⁾ ad' b⁽ᵈ⁾ (r' .unglue)
  
  R⁽ᵈᵉ⁾ ead b⁽ᵈᵉ⁾ (er .unglue) .liftr (s .unglue)
    : R⁽ᵈᵉ⁾ ead b⁽ᵈᵉ⁾ (er .unglue) (s .unglue)
        (R⁽ᵈᵉ⁾ ead b⁽ᵈᵉ⁾ (er .unglue) .trr (s .unglue))
  

For other theories the bootstrap is generated and checked at startup: an arity greater than 2, several added directions, and an external direction in a mode theory other than that of display type theory.

  $ narya ternary.ny
  A⁽𐞥ᵉ⁾ (e .fst) (refl u1 .fst) (refl u2 .fst) .trr (b .fst)
    : Qr A (v' .fst) (u1 .fst) (u2 .fst)
  
  A⁽𐞥ᵉ⁾ (e .snd) (refl u1 .snd) (refl u2 .snd) .liftr (b .snd)
    : A⁽𐞥ᵉ⁾ (e .snd) (refl u1 .snd) (refl u2 .snd) (b .snd)
        (A⁽𐞥ᵉ⁾ (e .snd) (refl u1 .snd) (refl u2 .snd) .trr (b .snd))
  
  A⁽𐞥ᵉ⁾ (e .fst) (refl u1 .fst) (refl u2 .fst)
    .trl (A⁽𐞥ᵉ⁾ (e .fst) (refl u1 .fst) (refl u2 .fst) .trr (b .fst))
    : Qr A (v .fst) (u1 .fst) (u2 .fst)
  
  a ⤇
  A⁽𐞥ᵉ⁾ (refl v .fst) (refl u1 .fst) (refl u2 .fst)
  .trr
    (g
       (C⁽𐞥ᵉ⁾ et⁽𐞥¹⁾ (Id C et .liftl a.0) (Id C et .liftl a.1)
            (Id C et .liftl a.2)
        .trl a.3))
    : {x₀ : C t'} {x₁ : C t'} {x₂ : C t'} (x₃ : Qr C (qrel t') x₀ x₁ x₂)
      →⁽𐞥⁾ Qr A (v .fst) (u1 .fst) (u2 .fst)
  
  A⁽ᵉ𐞥ᵉ⁾ (e⁽𐞥¹⁾ .fst) (e⁽𐞥¹⁾ .fst) (e⁽ᵉ¹⁾ .fst) (e⁽ᵉ¹⁾ .fst) (e⁽ᵉ¹⁾ .fst)
    .trr (h .fst)
    : A⁽ᵉ𐞥⁾ (qrel v' .fst) (qrel v' .fst) (refl v' .fst) (refl v' .fst)
        (refl v' .fst)
  

  $ narya several.ny
  A⁽𐞥ᵉ⁾ (e .fst) (refl u .fst) .trr (b .fst)
    : Qr A (v' .fst) (u .fst)
  
  A⁽ʳᵉ⁾ (e .fst) .trr (c .fst)
    : A⁽ʳ⁾ (v' .fst)
  
  A⁽ʳᵉ⁾ (e .snd) .liftr (c .snd)
    : A⁽ʳᵉ⁾ (e .snd) (c .snd) (A⁽ʳᵉ⁾ (e .snd) .trr (c .snd))
  
  A⁽ʳ𐞥ᵉ⁾ (eb .fst) (ec .fst) (refl w .fst) .trr (d .fst)
    : A⁽ʳ𐞥⁾ (b' .fst) (c' .fst) (w .fst)
  

  $ narya external.ny
  A⁽𐞥ᵉ⁾ (e .fst) (refl u .fst) .trr (b .fst)
    : Qr A (v' .fst) (u .fst)
  

If the bootstrap can't be generated, Narya warns and falls back to that of higher observational type theory alone, in which the added directions have no fibrancy.

  $ TMPDIR=/nonexistent narya ternary.ny 2>&1 | sed -e 's/narya[0-9a-f]*[.]options/narya.options/' | head -9
   ￫ warning[E2330]
   ￮ failed to bootstrap the fibrancy of the type theory:
     /nonexistent/narya.options: No such file or directory
  
   ￫ warning[E2329]
   ￭ $TESTCASE_ROOT/ternary.ny
   1 | option parametric q (qrel, Qr) ≔ 3
     ^ direction q of parametricity has no fibrancy yet:
       transport and lifting along e don't compute in types instantiated in it
