Transport and lifting in a codatatype with higher fields, in directions of parametricity, compute on those fields by transport and lifting in their types.

  $ narya identity.ny
  A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r)
    : Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))
  
  A⁽ᵖᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ .liftr.1 (refl s0 .a)))
      (sym (A⁽ᵉᵉ⁾ .liftr.1 (refl s1 .a)))
      (A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .liftr (s2 .r))
      (A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .liftr (s2 .r))
    .trr (s2 .s)
    : A⁽ᵖᵉ⁾ (A⁽ᵉᵉ⁾ .trr.1 (refl s0 .a)) (A⁽ᵉᵉ⁾ .trr.1 (refl s1 .a))
        (A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r))
        (A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r))
  
  A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .liftr (s2 .r)
    : A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) (s2 .r)
        (A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r))
  
  A⁽ᵖᵉ⁾ (Id A .liftl (s0 .a)) (Id A .liftl (s1 .a)) .trl (s2 .r)
    : Br A (Id A .trl (s0 .a)) (Id A .trl (s1 .a))
  
  A⁽ᵖᵉ⁾ (Id A .liftl (s0 .a)) (Id A .liftl (s1 .a)) .liftl (s2 .r)
    : A⁽ᵖᵉ⁾ (Id A .liftl (s0 .a)) (Id A .liftl (s1 .a))
        (A⁽ᵖᵉ⁾ (Id A .liftl (s0 .a)) (Id A .liftl (s1 .a)) .trl (s2 .r))
        (s2 .r)
  
  Id A .trr (t22 .q.12)
    : A
  
  Id A .trr (sym t22 .q.12)
    : A
  
  A⁽ᵖᵉᵉ⁾ (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .liftr (e0 .a))
      (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .liftr (e1 .a)) (x⁽ᵖᵉ⁾ .r.1)
      (y⁽ᵖᵉ⁾ .r.1)
    .trr (e2⁽²¹⁾ .r.1)
    : A⁽ᵖᵉ⁾ (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .trr (e0 .a))
        (A⁽ᵉᵉ⁾ (refl x .a) (refl y .a) .trr (e1 .a)) (rel x .r) (rel y .r)
  

  $ narya square.ny
  A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t)
    : Br A (x .a) (y .a)
  
  A⁽ᵖᵉᵖ⁾ (x⁽ᵉᵖ⁾ .a) (y⁽ᵉᵖ⁾ .a) .trr.1 (bb .t.1)
    : A⁽ᵖᵖ⁾ (rel x .a) (rel y .a)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b1 .t))
  
  A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .a))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .a)) (x⁽ᵖᵉ⁾ .t.1)
      (y⁽ᵖᵉ⁾ .t.1)
    .trr (sym bb .t.1)
    : A⁽ᵖᵖ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .a))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b1 .a)) (rel x .t) (rel y .t)
  
  A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t))
    .trr (bb .q.12)
    : A⁽ᵖᵖ⁾ (rel x .t) (rel y .t)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b1 .t))
  
  A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (x⁽ᵖᵉ⁾ .t.1)
      (y⁽ᵖᵉ⁾ .t.1)
    .trr (sym bb .q.12)
    : A⁽ᵖᵖ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b1 .t)) (rel x .t) (rel y .t)
  
  A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftl (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftl (b1 .t))
    .trl (bb .q.12)
    : A⁽ᵖᵖ⁾ (rel x .t) (rel y .t)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trl (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trl (b1 .t))
  
  A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t)
    : A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) (b0 .t)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b0 .t))
  
  A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t))
    .liftr (bb .q.12)
    : A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (bb .q.12)
        (A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .t.1) (y⁽ᵖᵉ⁾ .t.1)
             (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
             (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t))
         .trr (bb .q.12))
  
  A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (x⁽ᵖᵉ⁾ .t.1)
      (y⁽ᵖᵉ⁾ .t.1)
    .liftr (sym bb .q.12)
    : A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (x⁽ᵖᵉ⁾ .t.1)
        (y⁽ᵖᵉ⁾ .t.1) (sym bb .q.12)
        (A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b0 .t))
             (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b1 .t)) (x⁽ᵖᵉ⁾ .t.1)
             (y⁽ᵖᵉ⁾ .t.1)
         .trr (sym bb .q.12))
  

  $ narya iterated.ny
  A⁽ᵖᵉᵉ⁾ (x⁽ᵉᵉ⁾ .a) (y⁽ᵉᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1) .trr (q .r.1)
    : A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) (b0 .r) (b1 .r)
  
  A⁽ᵖᵉᵉ⁾ (refl i0 .a) (refl i1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1)
    .trr (j⁽²¹⁾ .r.1)
    : A⁽ᵖᵉ⁾ (i0 .a) (i1 .a) (rel x .r) (rel y .r)
  
  A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .a) (y⁽ᵖᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1) .trr (c .r.1)
    : A⁽ᵖᵖ⁾ (rel x .a) (rel y .a) (b0 .r) (b1 .r)
  
  A⁽ᵖᵖᵉ⁾ (refl b0 .a) (refl b1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1)
    .trr (sym c .r.1)
    : A⁽ᵖᵖ⁾ (b0 .a) (b1 .a) (rel x .r) (rel y .r)
  
  A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .a) (y⁽ᵖᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1) .liftr (c .r.1)
    : A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .a) (y⁽ᵖᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1) (c .r.1)
        (A⁽ᵖᵖᵉ⁾ (x⁽ᵖᵉ⁾ .a) (y⁽ᵖᵉ⁾ .a) (refl b0 .r.1) (refl b1 .r.1)
         .trr (c .r.1))
  
  A⁽ᵖᵖᵉ⁾ (refl b0 .a) (refl b1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1)
    .liftr (sym c .r.1)
    : A⁽ᵖᵖᵉ⁾ (refl b0 .a) (refl b1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1) (sym c .r.1)
        (A⁽ᵖᵖᵉ⁾ (refl b0 .a) (refl b1 .a) (x⁽ᵖᵉ⁾ .r.1) (y⁽ᵖᵉ⁾ .r.1)
         .trr (sym c .r.1))
  

  $ narya corecursive.ny
  B⁽ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (refl x .b) .trr (b .b)
    : Br B (A⁽ᵖᵉ⁾ (refl x .a) .trr (b .a)) (x .b)
  
  Id A .trr (b .n .a)
    : A
  
  A⁽ᵖᵉ⁾ (refl x .a) .trr (b .d .a)
    : Br A (x .a)
  
  Id B (Id A .liftr (b .d .n .a)) .trr (b .d .n .b)
    : B (Id A .trr (b .d .n .a))
  
  B⁽ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (refl x .b)
    .trr (b .g (S⁽ᵉ⁾ .trl x))
    : Br B (A⁽ᵖᵉ⁾ (refl x .a) .trr (b .a)) (x .b)
  
  A⁽ᵖᵉ⁾ (x⁽ᵖᵉ⁾ .n.1 .a) .trr (sym (bb .d.1) .n.1 .a)
    : Br A (rel x .n .a)
  
  A⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (x⁽ᵖᵉ⁾ .d.1 .d.1 .a)
    .trr (sym bb .d.1 .d.1 .a)
    : A⁽ᵖᵖ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .trr (b .a)) (rel x .d .d .a)
  
  B⁽ᵖᵖᵉ⁾ (A⁽ᵖᵉᵖ⁾ (x⁽ᵉᵖ⁾ .a) .liftr.1 (bb .a))⁽³¹²⁾
      (B⁽ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (refl x .b) .liftr (b .b))
      (x⁽ᵖᵉ⁾ .g.1 (S⁽ᵉ⁾ .liftl x))
    .trr (sym bb .g.1 (S⁽ᵖᵉ⁾ (S⁽ᵉ⁾ .liftl x) .trl (rel x)))
    : B⁽ᵖᵖ⁾ (sym (A⁽ᵖᵉᵖ⁾ (x⁽ᵉᵖ⁾ .a) .trr.1 (bb .a)))
        (B⁽ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) .liftr (b .a)) (refl x .b) .trr (b .b))
        (rel x .g x)
  

  $ narya parameters.ny
  S⁽ᵉ⁾ a2 .trr (s2 .r)
    : S a1
  
  a1 ↦
  B⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id B a2 .liftr (s0 .h)) (Id B a2 .liftr (s1 .h))
  .trr (s2 .f (Id B a2 .trl a1))
    : (b : B a1)
      → Br B (rel a1) (Id B a2 .trr (s0 .h)) (Id B a2 .trr (s1 .h))
  
  S⁽ᵉ⁾ (refl a0) .trr (s2 .r)
    : S a0
  
  a1 ↦
  B⁽ᵖᵉ⁾ a0⁽ᵖᵉ⁾ (refl s0 .h) (refl s1 .h)
  .trr (s2 .f (Id B (refl a0) .trl a1))
    : (b : B a0) → Br B (rel a0) (s0 .h) (s1 .h)
  

  $ narya directions.ny
  A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b .r)
    : Br A (x .a) (y .a)
  
  A⁽𐞥ᵉ⁾ (refl x .a) .trr (u .s)
    : Un A (x .a)
  
  A⁽ᵖᵉ𐞥⁾ (x⁽ᵉ𐞥⁾ .a) (y⁽ᵉ𐞥⁾ .a) .trr.1 (bq .r.1)
    : A⁽ᵖ𐞥⁾ (srel x .a) (srel y .a)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b .r))
  
  A⁽𐞥ᵖᵉ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b .a)) (x⁽𐞥ᵉ⁾ .s.1)
      (y⁽𐞥ᵉ⁾ .s.1)
    .trr (bq⁽²¹⁾ .s.1)
    : A⁽𐞥ᵖ⁾ (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b .a)) (srel x .s)
        (srel y .s)
  
  A⁽ᵖ𐞥ᵉ⁾ (x⁽𐞥ᵉ⁾ .s.1) (y⁽𐞥ᵉ⁾ .s.1)
      (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .liftr (b .r))
    .trr (bq .m.12)
    : A⁽ᵖ𐞥⁾ (srel x .s) (srel y .s)
        (A⁽ᵖᵉ⁾ (refl x .a) (refl y .a) .trr (b .r))
  

  $ narya nullary.ny
  A⁽ᵖᵉ⁾ . .trr (b .r)
    : Br A .
  
  A⁽ᵖᵖᵉ⁾ . . .trr (c .r.1)
    : A⁽ᵖᵖ⁾ . .
  
  A⁽ᵖᵖᵉ⁾ . . .trr (sym c .r.1)
    : A⁽ᵖᵖ⁾ . .
  
  A⁽ᵖᵖᵉ⁾ . . .trr (c .m.12)
    : A⁽ᵖᵖ⁾ . .
  
  A⁽ᵖᵖᵉ⁾ . . .liftl (sym c .m.12)
    : A⁽ᵖᵖᵉ⁾ . . (A⁽ᵖᵖᵉ⁾ . . .trl (sym c .m.12)) (sym c .m.12)
  

  $ narya dtt.ny
  Id A .trr (x .a)
    : A
  
  A⁽ᵈᵉ⁾ (refl x .a) .trr (b .a)
    : A⁽ᵈ⁾ (x .a)
  
  A⁽ᵈᵉ⁾ (refl x .a) .trr (b .r)
    : A⁽ᵈ⁾ (x .a)
  
  A⁽ᵈᵉ⁾ (refl x .a) .trr (b .n .r)
    : A⁽ᵈ⁾ (x .a)
  
  A⁽ᵈᵉ⁾ (refl x .a) .liftr (b .r)
    : A⁽ᵈᵉ⁾ (refl x .a) (b .r) (A⁽ᵈᵉ⁾ (refl x .a) .trr (b .r))
  

  $ narya cube.ny
  A⁽ᵖᵖᵉ⁾ (refl x02 .t.1) (refl x12 .t.1) (refl x20 .t.1) (refl x21 .t.1)
    .trr (x22 .q.12)
    : A⁽ᵖᵖ⁾ (x02 .t) (x12 .t) (x20 .t) (x21 .t)
  
  A⁽ᵖᵖᵉ⁾ (refl x02 .a) (refl x12 .a) (refl x20 .t.1) (refl x21 .t.1)
    .trr (x22 .t.1)
    : A⁽ᵖᵖ⁾ (x02 .a) (x12 .a) (x20 .t) (x21 .t)
  
  A⁽ᵖᵖᵖᵉ⁾ (x02⁽ᵖ¹ᵉ⁾ .t.1) (x12⁽ᵖ¹ᵉ⁾ .t.1) (refl x22 .t.1) (refl y22 .t.1)
      (x20⁽ᵖᵉ⁾ .q.12) (x21⁽ᵖᵉ⁾ .q.12)
    .trr (z⁽¹³²⁾ .q.12)
    : A⁽ᵖᵖᵖ⁾ (x02⁽ᵖ¹⁾ .t.1) (x12⁽ᵖ¹⁾ .t.1) (x22 .t.1) (y22 .t.1)
        (rel x20 .q.12) (rel x21 .q.12)
  
  A⁽ᵖᵖᵖᵉ⁾ (x22⁽²¹ᵉ⁾ .t.1) (y22⁽²¹ᵉ⁾ .t.1) (x20⁽ᵖ¹ᵉ⁾ .t.1) (x21⁽ᵖ¹ᵉ⁾ .t.1)
      (x02⁽ᵖ¹ᵉ⁾ .q.12) (x12⁽ᵖ¹ᵉ⁾ .q.12)
    .trr (z⁽³²¹⁾ .q.12)
    : A⁽ᵖᵖᵖ⁾ (sym x22 .t.1) (sym y22 .t.1) (x20⁽ᵖ¹⁾ .t.1) (x21⁽ᵖ¹⁾ .t.1)
        (x02⁽ᵖ¹⁾ .q.12) (x12⁽ᵖ¹⁾ .q.12)
  
  A⁽ᵖᵖᵖᵉ⁾ (refl x22 .a) (refl y22 .a) (x02⁽ᵖ¹ᵉ⁾ .t.1) (x12⁽ᵖ¹ᵉ⁾ .t.1)
      (x20⁽ᵖ¹ᵉ⁾ .t.1) (x21⁽ᵖ¹ᵉ⁾ .t.1)
    .liftr (z⁽³¹²⁾ .t.1)
    : A⁽ᵖᵖᵖᵉ⁾ (refl x22 .a) (refl y22 .a) (x02⁽ᵖ¹ᵉ⁾ .t.1) (x12⁽ᵖ¹ᵉ⁾ .t.1)
        (x20⁽ᵖ¹ᵉ⁾ .t.1) (x21⁽ᵖ¹ᵉ⁾ .t.1) (z⁽³¹²⁾ .t.1)
        (A⁽ᵖᵖᵖᵉ⁾ (refl x22 .a) (refl y22 .a) (x02⁽ᵖ¹ᵉ⁾ .t.1) (x12⁽ᵖ¹ᵉ⁾ .t.1)
             (x20⁽ᵖ¹ᵉ⁾ .t.1) (x21⁽ᵖ¹ᵉ⁾ .t.1)
         .trr (z⁽³¹²⁾ .t.1))
  

  $ narya modal.ny
  Id C a2 .trr (s0 .h)
    : C a1
  
  C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h)) .trr (s2 .r)
    : Br C (rel a1) (Id C a2 .trr (s0 .h)) (Id C a2 .trr (s1 .h))
  
  C⁽ᵖᵉᵉ⁾ a2⁽ᵖᵉ¹⁾ (sym (C⁽ᵉᵉ⁾ a2⁽¹ᵉ⁾ .liftr.1 (refl s0 .h)))
      (sym (C⁽ᵉᵉ⁾ a2⁽¹ᵉ⁾ .liftr.1 (refl s1 .h)))
      (C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h))
       .liftr (s2 .r))
      (C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h))
       .liftr (s2 .r))
    .trr (s2 .s)
    : C⁽ᵖᵉ⁾ a1⁽ᵖᵉ⁾ (C⁽ᵉᵉ⁾ a2⁽¹ᵉ⁾ .trr.1 (refl s0 .h))
        (C⁽ᵉᵉ⁾ a2⁽¹ᵉ⁾ .trr.1 (refl s1 .h))
        (C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h))
         .trr (s2 .r))
        (C⁽ᵖᵉ⁾ a2⁽ᵖ¹⁾ (Id C a2 .liftr (s0 .h)) (Id C a2 .liftr (s1 .h))
         .trr (s2 .r))
  
  C⁽ᵖᵉ⁾ a0⁽ᵖᵉ⁾ (refl s0 .h) (refl s1 .h) .trr (s2 .r)
    : Br C (rel a0) (s0 .h) (s1 .h)
  

  $ narya modalfields.ny
  Id A .trr (s0 .a)
    : A
  
  Id A .trr ((s0 :♭| _) .g)
    : A
  
  A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr (s2 .r)
    : Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))
  
  A⁽ᵖᵉ⁾ (Id A .liftr (s0 .a)) (Id A .liftr (s1 .a)) .trr ((s2 :♭| _) .k)
    : Br A (Id A .trr (s0 .a)) (Id A .trr (s1 .a))
  
