Fibrancy in added directions of parametricity.  The bootstrap of a theory with added directions gives their instantiated types fibrancy along e (an 'id' field for each direction), so that transport and lifting along e compute in them.  For common theories it is precompiled, as for one added internal direction of arity at most 2 (with any letter):

  $ narya nullary.ny
  A⁽ᵖᵉ⁾ . .trr (b .fst)
    : Br A .
  
  A⁽ᵖᵉ⁾ . .liftr (b .snd)
    : A⁽ᵖᵉ⁾ . (b .snd) (A⁽ᵖᵉ⁾ . .trr (b .snd))
  
  A⁽ᵖᵉ⁾ . .trl (A⁽ᵖᵉ⁾ . .trr (b .fst))
    : Br A .
  
  a ⤇ A⁽ᵖᵉ⁾ . .trr (g (C⁽ᵖᵉ⁾ et⁽ᵖ¹⁾ . .trl a.0))
    : (x₀ : Br C (rel t') .) →⁽ᵖ⁾ Br A .
  
  A⁽ᵉᵖᵉ⁾ (e⁽ᵖ¹⁾ .fst) (e⁽ᵖ¹⁾ .fst) . .trr (h .fst)
    : A⁽ᵉᵖ⁾ (rel v' .fst) (rel v' .fst) .
  

  $ narya unary.ny
  A⁽ᵖᵉ⁾ (e .fst) .trr (b .fst)
    : Br A (v' .fst)
  
  A⁽ᵖᵉ⁾ (e .snd) .liftr (b .snd)
    : A⁽ᵖᵉ⁾ (e .snd) (b .snd) (A⁽ᵖᵉ⁾ (e .snd) .trr (b .snd))
  
  A⁽ᵖᵉ⁾ (e .fst) .trl (A⁽ᵖᵉ⁾ (e .fst) .trr (b .fst))
    : Br A (v .fst)
  
  a ⤇
  A⁽ᵖᵉ⁾ (refl v .fst) .trr (g (C⁽ᵖᵉ⁾ et⁽ᵖ¹⁾ (Id C et .liftl a.0) .trl a.1))
    : {x₀ : C t'} (x₁ : Br C (rel t') x₀) →⁽ᵖ⁾ Br A (v .fst)
  
  A⁽ᵉᵖᵉ⁾ (e⁽ᵖ¹⁾ .fst) (e⁽ᵖ¹⁾ .fst) (e⁽ᵉ¹⁾ .fst) .trr (h .fst)
    : A⁽ᵉᵖ⁾ (rel v' .fst) (rel v' .fst) (refl v' .fst)
  
  A⁽ᵖᵉᵉ⁾ (e⁽ᵉ¹⁾ .fst) (f0 .fst) (f1 .fst) .trr (c .fst)
    : A⁽ᵖᵉ⁾ (refl v' .fst) (b' .fst) (b1' .fst)
  
  A⁽ᵖᵉᵉ⁾ (e⁽ᵉ¹⁾ .snd) (f0 .snd) (f1 .snd) .liftr (c .snd)
    : A⁽ᵖᵉᵉ⁾ (e⁽ᵉ¹⁾ .snd) (f0 .snd) (f1 .snd) (c .snd)
        (A⁽ᵖᵉᵉ⁾ (e⁽ᵉ¹⁾ .snd) (f0 .snd) (f1 .snd) .trr (c .snd))
  

  $ narya binary.ny
  A⁽ᵖᵉ⁾ (e .fst) (refl u1 .fst) .trr (b .fst)
    : Br A (v' .fst) (u1 .fst)
  
  A⁽ᵖᵉ⁾ (e .snd) (refl u1 .snd) .liftr (b .snd)
    : A⁽ᵖᵉ⁾ (e .snd) (refl u1 .snd) (b .snd)
        (A⁽ᵖᵉ⁾ (e .snd) (refl u1 .snd) .trr (b .snd))
  
  A⁽ᵖᵉ⁾ (e .fst) (refl u1 .fst)
    .trl (A⁽ᵖᵉ⁾ (e .fst) (refl u1 .fst) .trr (b .fst))
    : Br A (v .fst) (u1 .fst)
  
  a ⤇
  A⁽ᵖᵉ⁾ (refl v .fst) (refl u1 .fst)
  .trr (g (C⁽ᵖᵉ⁾ et⁽ᵖ¹⁾ (Id C et .liftl a.0) (Id C et .liftl a.1) .trl a.2))
    : {x₀ : C t'} {x₁ : C t'} (x₂ : Br C (rel t') x₀ x₁)
      →⁽ᵖ⁾ Br A (v .fst) (u1 .fst)
  
  A⁽ᵉᵖᵉ⁾ (e⁽ᵖ¹⁾ .fst) (e⁽ᵖ¹⁾ .fst) (e⁽ᵉ¹⁾ .fst) (e⁽ᵉ¹⁾ .fst) .trr (h .fst)
    : A⁽ᵉᵖ⁾ (rel v' .fst) (rel v' .fst) (refl v' .fst) (refl v' .fst)
  

  $ narya glue.ny
  B⁽ᵉᵖᵉ⁾ (f⁽ᵖᵉ⁾ ea⁽ᵖ¹⁾) b⁽ᵖᵉ⁾ (er .unglue) (er1 .unglue) .trr (s .unglue)
    : B⁽ᵉᵖ⁾ (rel f (rel a')) (rel b) (r' .unglue) (r1' .unglue)
  
  B⁽ᵉᵖᵉ⁾ (f⁽ᵖᵉ⁾ ea⁽ᵖ¹⁾) b⁽ᵖᵉ⁾ (er .unglue) (er1 .unglue) .liftr (s .unglue)
    : B⁽ᵉᵖᵉ⁾ (f⁽ᵖᵉ⁾ ea⁽ᵖ¹⁾) b⁽ᵖᵉ⁾ (er .unglue) (er1 .unglue) (s .unglue)
        (B⁽ᵉᵖᵉ⁾ (f⁽ᵖᵉ⁾ ea⁽ᵖ¹⁾) b⁽ᵖᵉ⁾ (er .unglue) (er1 .unglue)
         .trr (s .unglue))
  

The precompiled bootstrap applies to a direction with any letter:

  $ narya glue-q.ny
  B⁽ᵉ𐞥ᵉ⁾ (f⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾) b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) .trr (s .unglue)
    : B⁽ᵉ𐞥⁾ (qrel f (qrel a')) (qrel b) (r' .unglue) (r1' .unglue)
  
  B⁽ᵉ𐞥ᵉ⁾ (f⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾) b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) .liftr (s .unglue)
    : B⁽ᵉ𐞥ᵉ⁾ (f⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾) b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) (s .unglue)
        (B⁽ᵉ𐞥ᵉ⁾ (f⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾) b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue)
         .trr (s .unglue))
  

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
  B⁽ᵉᵈᵉ⁾ (f⁽ᵈᵉ⁾ ead) b⁽ᵈᵉ⁾ (er .unglue) .trr (s .unglue)
    : B⁽ᵉᵈ⁾ (f⁽ᵈ⁾ ad') b⁽ᵈ⁾ (r' .unglue)
  
  B⁽ᵉᵈᵉ⁾ (f⁽ᵈᵉ⁾ ead) b⁽ᵈᵉ⁾ (er .unglue) .liftr (s .unglue)
    : B⁽ᵉᵈᵉ⁾ (f⁽ᵈᵉ⁾ ead) b⁽ᵈᵉ⁾ (er .unglue) (s .unglue)
        (B⁽ᵉᵈᵉ⁾ (f⁽ᵈᵉ⁾ ead) b⁽ᵈᵉ⁾ (er .unglue) .trr (s .unglue))
  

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
  

  $ narya glue-ternary.ny
  B⁽ᵉ𐞥ᵉ⁾ (f⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾) b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) (er1 .unglue)
    .trr (s .unglue)
    : B⁽ᵉ𐞥⁾ (qrel f (qrel a')) (qrel b) (r' .unglue) (r1' .unglue)
        (r1' .unglue)
  
  B⁽ᵉ𐞥ᵉ⁾ (f⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾) b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) (er1 .unglue)
    .liftr (s .unglue)
    : B⁽ᵉ𐞥ᵉ⁾ (f⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾) b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) (er1 .unglue)
        (s .unglue)
        (B⁽ᵉ𐞥ᵉ⁾ (f⁽𐞥ᵉ⁾ ea⁽𐞥¹⁾) b⁽𐞥ᵉ⁾ (er .unglue) (er1 .unglue) (er1 .unglue)
         .trr (s .unglue))
  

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
