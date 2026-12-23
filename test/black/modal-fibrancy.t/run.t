Transport and lifting in a codatatype or record type with modal fields compute on those fields by transport and lifting in their types.

  $ narya spatial.ny
  Id A .trr ((s0 :♭| _) .g)
    : A
  
  Id B (Id A .liftr ((s0 :♭| _) .g)) .trr ((s0 :♭| _) .h)
    : B (Id A .trr ((s0 :♭| _) .g))
  
  Id B (Id A .liftr ((s0 :♭| _) .g)) .liftr ((s0 :♭| _) .h)
    : Id B (Id A .liftr ((s0 :♭| _) .g)) ((s0 :♭| _) .h)
        (Id B (Id A .liftr ((s0 :♭| _) .g)) .trr ((s0 :♭| _) .h))
  
  Id B (Id A .liftl ((s0 :♭| _) .g)) .trl ((s0 :♭| _) .h)
    : B (Id A .trl ((s0 :♭| _) .g))
  
  A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i2 :♭| _) .g)
    : Id A ((s0 :♭| _) .g) ((s1 :♭| _) .g)
  
  B⁽ᵉᵉ⁾
      (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((i2 :♭| _) .g))
      ((refl s0 :♭| _) .h) ((refl s1 :♭| _) .h)
    .trr ((i2 :♭| _) .h)
    : Id B
        (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i2 :♭| _) .g))
        ((s0 :♭| _) .h) ((s1 :♭| _) .h)
  
  B⁽ᵖᵉ⁾
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((s2 :♭| _) .g))
      ((refl s0 :♭| _) .h) ((refl s1 :♭| _) .h)
    .trr ((s2 :♭| _) .h)
    : Br B
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .g))
        ((s0 :♭| _) .h) ((s1 :♭| _) .h)
  
  B⁽ᵖᵉᵖ⁾
      (A⁽ᵖᵉᵖ⁾ ((s0⁽ᵉᵖ⁾ :♭| _) .g) ((s1⁽ᵉᵖ⁾ :♭| _) .g)
       .liftr.1 ((b2 :♭| _) .g)) ((s0⁽ᵉᵖ⁾ :♭| _) .h) ((s1⁽ᵉᵖ⁾ :♭| _) .h)
    .trr.1 ((b2 :♭| _) .h)
    : B⁽ᵖᵖ⁾
        (A⁽ᵖᵉᵖ⁾ ((s0⁽ᵉᵖ⁾ :♭| _) .g) ((s1⁽ᵉᵖ⁾ :♭| _) .g)
         .trr.1 ((b2 :♭| _) .g)) ((rel s0 :♭| _) .h) ((rel s1 :♭| _) .h)
        (B⁽ᵖᵉ⁾
             (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
              .liftr ((s2 :♭| _) .g)) ((refl s0 :♭| _) .h)
             ((refl s1 :♭| _) .h)
         .trr ((s2 :♭| _) .h))
        (B⁽ᵖᵉ⁾
             (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
              .liftr ((t2 :♭| _) .g)) ((refl s0 :♭| _) .h)
             ((refl s1 :♭| _) .h)
         .trr ((t2 :♭| _) .h))
  
  B⁽ᵉᵖ⁾ (A⁽ᵉᵖ⁾ .liftr.1 ((s2 :♭| _) .g)) .trr.1 ((s2 :♭| _) .h)
    : Br B (A⁽ᵉᵖ⁾ .trr.1 ((s2 :♭| _) .g))
        (Id B (Id A .liftr ((s0 :♭| _) .g)) .trr ((s0 :♭| _) .h))
        (Id B (Id A .liftr ((s1 :♭| _) .g)) .trr ((s1 :♭| _) .h))
  

  $ narya higher.ny
  A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
    .trr ((s2 :♭| _) .k)
    : Br A (Id A .trr ((s0 :♭| _) .g)) (Id A .trr ((s1 :♭| _) .g))
  
  A⁽ᵖᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ .liftr.1 ((refl s0 :♭| _) .g)))
      (sym (A⁽ᵉᵉ⁾ .liftr.1 ((refl s1 :♭| _) .g)))
      (A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
       .liftr ((s2 :♭| _) .k))
      (A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
       .liftr ((s2 :♭| _) .k))
    .trr ((s2 :♭| _) .j)
    : A⁽ᵖᵉ⁾ (A⁽ᵉᵉ⁾ .trr.1 ((refl s0 :♭| _) .g))
        (A⁽ᵉᵉ⁾ .trr.1 ((refl s1 :♭| _) .g))
        (A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
         .trr ((s2 :♭| _) .k))
        (A⁽ᵖᵉ⁾ (Id A .liftr ((s0 :♭| _) .g)) (Id A .liftr ((s1 :♭| _) .g))
         .trr ((s2 :♭| _) .k))
  
  A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .k)
    : Br A ((s0 :♭| _) .g) ((s1 :♭| _) .g)
  
  A⁽ᵖᵉᵉ⁾ ((s0⁽ᵉᵉ⁾ :♭| _) .g) ((s1⁽ᵉᵉ⁾ :♭| _) .g)
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((s2 :♭| _) .k))
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((s2 :♭| _) .k))
    .trr ((s2 :♭| _) .j)
    : A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .k))
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .k))
  
  A⁽ᵖᵉᵖ⁾ ((s0⁽ᵉᵖ⁾ :♭| _) .g) ((s1⁽ᵉᵖ⁾ :♭| _) .g) .trr.1 ((b2 :♭| _) .k.1)
    : A⁽ᵖᵖ⁾ ((rel s0 :♭| _) .g) ((rel s1 :♭| _) .g)
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .k))
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((t2 :♭| _) .k))
  
  A⁽ᵖᵖᵉ⁾
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((s2 :♭| _) .g))
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((t2 :♭| _) .g))
      ((s0⁽ᵖᵉ⁾ :♭| _) .k.1) ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
    .trr ((sym b2 :♭| _) .k.1)
    : A⁽ᵖᵖ⁾
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((s2 :♭| _) .g))
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((t2 :♭| _) .g))
        ((rel s0 :♭| _) .k) ((rel s1 :♭| _) .k)
  
  A⁽ᵖᵖᵉ⁾
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((s2 :♭| _) .g))
      (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((t2 :♭| _) .g))
      ((s0⁽ᵖᵉ⁾ :♭| _) .k.1) ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
    .liftr ((sym b2 :♭| _) .k.1)
    : A⁽ᵖᵖᵉ⁾
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((s2 :♭| _) .g))
        (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
         .liftr ((t2 :♭| _) .g)) ((s0⁽ᵖᵉ⁾ :♭| _) .k.1) ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
        ((sym b2 :♭| _) .k.1)
        (A⁽ᵖᵖᵉ⁾
             (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
              .liftr ((s2 :♭| _) .g))
             (A⁽ᵖᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g)
              .liftr ((t2 :♭| _) .g)) ((s0⁽ᵖᵉ⁾ :♭| _) .k.1)
             ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
         .trr ((sym b2 :♭| _) .k.1))
  
  A⁽ᵖᵉᵉ⁾
      (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((i0 :♭| _) .g))
      (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .liftr ((i1 :♭| _) .g))
      ((s0⁽ᵖᵉ⁾ :♭| _) .k.1) ((s1⁽ᵖᵉ⁾ :♭| _) .k.1)
    .trr ((j⁽²¹⁾ :♭| _) .k.1)
    : A⁽ᵖᵉ⁾
        (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i0 :♭| _) .g))
        (A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i1 :♭| _) .g))
        ((rel s0 :♭| _) .k) ((rel s1 :♭| _) .k)
  

  $ narya parameter.ny
  Sh⁽ᵉ⁾ XY .trr s
    : Sh Y
  
  XY .trr ((s :♭| _) .g)
    : Y
  
  XY .liftr ((s :♭| _) .g)
    : XY ((s :♭| _) .g) (XY .trr ((s :♭| _) .g))
  
  z ↦ XY .trr ((z :♭| _) .g)
    : (z :♭| Sh X) → Y
  
  X⁽ᵉᵉ⁾ ((refl s :♭| _) .g) ((refl s' :♭| _) .g) .trr ((i :♭| _) .g)
    : Id X ((s :♭| _) .g) ((s' :♭| _) .g)
  

  $ narya record.ny
  (g ≔ XY .trr ((s :♭| _) .g),
   h ≔
     XY⁽ᵉ¹⁾ (XY .liftr ((s :♭| _) .g)) (XY .liftr ((s :♭| _) .g))
       .trr ((s :♭| _) .h))
    : Sh Y
  
  (g ≔ XY .liftr ((s :♭| _) .g),
   h ≔
     XY⁽ᵉ¹⁾ (XY .liftr ((s :♭| _) .g)) (XY .liftr ((s :♭| _) .g))
       .liftr ((s :♭| _) .h))
    : Sh⁽ᵉ⁾ XY (g ≔ (s :♭| _) .g, h ≔ (s :♭| _) .h)
        (g ≔ XY .trr ((s :♭| _) .g),
         h ≔
           XY⁽ᵉ¹⁾ (XY .liftr ((s :♭| _) .g)) (XY .liftr ((s :♭| _) .g))
             .trr ((s :♭| _) .h))
  
  z ↦
  (g ≔ XY .trr ((z :♭| _) .g),
   h ≔
     XY⁽ᵉ¹⁾ (XY .liftr ((z :♭| _) .g)) (XY .liftr ((z :♭| _) .g))
       .trr ((z :♭| _) .h))
    : Sh X → Sh Y
  
  (g ≔ X⁽ᵉᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g) .trr ((i :♭| _) .g),
   h ≔
     X⁽ᵉᵉᵉ⁾
         (X⁽ᵉᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g) .liftr ((i :♭| _) .g))
         (X⁽ᵉᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g) .liftr ((i :♭| _) .g))
         ((refl s :♭| _) .h) ((refl t :♭| _) .h)
       .trr ((i :♭| _) .h))
    : Sh⁽ᵉ⁾ (Id X) (g ≔ (s :♭| _) .g, h ≔ (s :♭| _) .h)
        (g ≔ (t :♭| _) .g, h ≔ (t :♭| _) .h)
  
  (g ≔ X⁽ᵖᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g) .trr ((b :♭| _) .g),
   h ≔
     X⁽ᵉᵖᵉ⁾
         (X⁽ᵖᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g) .liftr ((b :♭| _) .g))
         (X⁽ᵖᵉ⁾ ((refl s :♭| _) .g) ((refl t :♭| _) .g) .liftr ((b :♭| _) .g))
         ((refl s :♭| _) .h) ((refl t :♭| _) .h)
       .trr ((b :♭| _) .h))
    : Sh⁽ᵖ⁾ (Br X) (g ≔ (s :♭| _) .g, h ≔ (s :♭| _) .h)
        (g ≔ (t :♭| _) .g, h ≔ (t :♭| _) .h)
  

  $ narya discrete.ny
  Id A .trr ((s0 :♭| _) .g)
    : A
  
  A⁽ᵉᵉ⁾ ((refl s0 :♭| _) .g) ((refl s1 :♭| _) .g) .trr ((i2 :♭| _) .g)
    : Id A ((s0 :♭| _) .g) ((s1 :♭| _) .g)
  
  A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .trr (s2 .r)
    : Br A (s0 .a) (s1 .a)
  
  A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .liftr (s2 .a))
      (A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .liftr (t2 .a)) (s0⁽ᵖᵉ⁾ .r.1)
      (s1⁽ᵖᵉ⁾ .r.1)
    .trr (sym b2 .r.1)
    : A⁽ᵖᵖ⁾ (A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .trr (s2 .a))
        (A⁽ᵖᵉ⁾ (refl s0 .a) (refl s1 .a) .trr (t2 .a)) (rel s0 .r)
        (rel s1 .r)
  
  A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r)
    : Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))
  

  $ narya dtt.ny
  Id A .trr ((r0 :△| _) .g)
    : A
  
  A⁽ᵉᵉ⁾ ((refl r0 :△| _) .g) ((refl r1 :△| _) .g) .trr ((ri :△| _) .g)
    : Id A ((r0 :△| _) .g) ((r1 :△| _) .g)
  
  A⁽ᵈᵉ⁾ (refl s0 .a) .trr (sd .a)
    : A⁽ᵈ⁾ (s0 .a)
  
  A⁽ᵈᵉ⁾ (refl q0 .a) .trr (qd .r)
    : A⁽ᵈ⁾ (q0 .a)
  
  Id A .trr ((q0 :△◇| _) .g)
    : A
  

  $ narya cospatial.ny
  Id B y2 .trr (s0 .a)
    : B y1
  
  Id A .trr ((s0 :ʃ| _) .g)
    : A
  
  Id B (Id A .liftr ((s0 :ʃ| _) .g)) .liftr ((s0 :ʃ| _) .h)
    : Id B (Id A .liftr ((s0 :ʃ| _) .g)) ((s0 :ʃ| _) .h)
        (Id B (Id A .liftr ((s0 :ʃ| _) .g)) .trr ((s0 :ʃ| _) .h))
  
  B⁽ᵉᵉ⁾
      (A⁽ᵉᵉ⁾ ((refl s0 :ʃ| _) .g) ((refl s1 :ʃ| _) .g) .liftr ((i :ʃ| _) .g))
      ((refl s0 :ʃ| _) .h) ((refl s1 :ʃ| _) .h)
    .trr ((i :ʃ| _) .h)
    : Id B
        (A⁽ᵉᵉ⁾ ((refl s0 :ʃ| _) .g) ((refl s1 :ʃ| _) .g) .trr ((i :ʃ| _) .g))
        ((s0 :ʃ| _) .h) ((s1 :ʃ| _) .h)
  
  z ↦ Id B (Id A .liftr ((z :ʃ| _) .g)) .trr ((z :ʃ| _) .h)
    : (z :ʃ| S y0) → B (Id A .trr ((z :ʃ| _) .g))
  

  $ narya tconn.ny
  DD .trr ((s :◇| _) .g)
    : D'
  
  D⁽ᵖᵉ⁾ ((refl s :◇| _) .g) .trr ((b :◇| _) .k)
    : Br D ((s :◇| _) .g)
  

  $ narya composite.ny
  Id A .trr ((q :△◇| _) .g)
    : A
  
  A⁽ᵖᵉ⁾ ((refl q :△◇| _) .g) .trr ((qb :△◇| _) .g)
    : Br A ((q :△◇| _) .g)
  

  $ narya gwpt.ny
  Id D .trr ((q :◇| _) .d)
    : D
  
  D⁽ᵖᵉ⁾ ((refl q :◇| _) .d) .trr ((qb :◇| _) .k)
    : Br D ((q :◇| _) .d)
  

  $ narya bridge.ny
  (G⁽ᵉ⁾ a2 b2 .trr z0 :♭| _) .g
    : X
  
  (G⁽ᵉ⁾ a2 b2 .liftr z0 :♭| _) .g
    : Id X ((z0 :♭| _) .g) ((G⁽ᵉ⁾ a2 b2 .trr z0 :♭| _) .g)
  
  (G⁽ᵉᵉ⁾ (refl a2) (refl b2) (refl z0) (refl z1) .trr w :♭| _) .g
    : Id X ((z0 :♭| _) .g) ((z1 :♭| _) .g)
  

  $ narya stream.ny
  Id X .trr (((s :♭| _) .tail :♭| _) .head)
    : X
  
  X⁽ᵉᵉ⁾ (((refl s :♭| _) .tail :♭| _) .head)
      (((refl t :♭| _) .tail :♭| _) .head)
    .trr (((i :♭| _) .tail :♭| _) .head)
    : Id X (((s :♭| _) .tail :♭| _) .head) (((t :♭| _) .tail :♭| _) .head)
  
  X⁽ᵖᵉ⁾ ((refl s :♭| _) .head) .trr ((b :♭| _) .c)
    : Br X ((s :♭| _) .head)
  
  X⁽ᵖᵉ⁾ (((refl s :♭| _) .tail :♭| _) .head)
    .trr (((b :♭| _) .tail :♭| _) .c)
    : Br X (((s :♭| _) .tail :♭| _) .head)
  

  $ narya nullary.ny
  X⁽ᵖᵉ⁾ . .trr ((b :♭| _) .c)
    : Br X .
  
  X⁽ᵖᵉ⁾ . .trr ((b :♭| _) .g)
    : Br X .
  
  X⁽ᵖᵖᵉ⁾ . . .trr ((c :♭| _) .c.1)
    : X⁽ᵖᵖ⁾ . .
  
  X⁽ᵖᵖᵉ⁾ . . .liftr ((sym c :♭| _) .c.1)
    : X⁽ᵖᵖᵉ⁾ . . ((sym c :♭| _) .c.1) (X⁽ᵖᵖᵉ⁾ . . .trr ((sym c :♭| _) .c.1))
  

If a modal field is rejected, that is the only error.

  $ narya rejected.ny
   ￫ error[E0100]
   ￭ $TESTCASE_ROOT/rejected.ny
   9 | def G : Br Type A B ≔ codata [ (z :♭| _) .g : X ]
     ^ unimplemented: nonparametric modal fields of higher-dimensional codatatypes
  
  [1]
