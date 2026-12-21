  $ narya tr.ny
  A₂ .trr
    : A₀ → A₁
  
  A₂ .trl
    : A₁ → A₀
  
  A₂ .liftr
    : (x₀ : A₀) → A₂ x₀ (A₂ .trr x₀)
  
  A₂ .liftl
    : (x₁ : A₁) → A₂ (A₂ .trl x₁) x₁
  
  A₂ .trr a₀
    : A₁
  
  A₂ .liftr a₀
    : A₂ a₀ (A₂ .trr a₀)
  
  A₂ .trl a₁
    : A₀
  
  A₂ .liftl a₁
    : A₂ (A₂ .trl a₁) a₁
  

  $ narya tr2.ny
  A22 .trr.1
    : {𝑥₀ : A00} {𝑥₁ : A01} (𝑥₂ : A02 𝑥₀ 𝑥₁)
      →⁽ᵉ⁾ A12 (A20 .trr 𝑥₀) (A21 .trr 𝑥₁)
  
  A22 .trr.1 a02
    : A12 (A20 .trr a00) (A21 .trr a01)
  
  A20 .trr a00
    : A10
  
  A21 .trr a01
    : A11
  
  A22 .liftr.1
    : {x₀₀ : A00} {x₀₁ : A01} (x₀₂ : A02 x₀₀ x₀₁)
      →⁽ᵉ⁾ A22 x₀₂ (A22 .trr.1 x₀₂) (A20 .liftr x₀₀) (A21 .liftr x₀₁)
  
  A22 .liftr.1 a02
    : A22 a02 (A22 .trr.1 a02) (A20 .liftr a00) (A21 .liftr a01)
  
  A20 .liftr a00
    : A20 a00 (A20 .trr a00)
  
  A21 .liftr a01
    : A21 a01 (A21 .trr a01)
  
  A22 .trl.1
    : {𝑥₀ : A10} {𝑥₁ : A11} (𝑥₂ : A12 𝑥₀ 𝑥₁)
      →⁽ᵉ⁾ A02 (A20 .trl 𝑥₀) (A21 .trl 𝑥₁)
  
  A22 .trl.1 a12
    : A02 (A20 .trl a10) (A21 .trl a11)
  
  A20 .trl a10
    : A00
  
  A21 .trl a11
    : A01
  
  A22 .trr.2
    : {𝑥₀ : A00} {𝑥₁ : A10} (𝑥₂ : A20 𝑥₀ 𝑥₁)
      →⁽ᵉ⁾ A21 (A02 .trr 𝑥₀) (A12 .trr 𝑥₁)
  
  A22 .trr.2 a20
    : A21 (A02 .trr a00) (A12 .trr a10)
  
  sym A22 .trr.1 a20
    : A21 (A02 .trr a00) (A12 .trr a10)
  
  A02 .trr a00
    : A01
  
  A12 .trr a10
    : A11
  
  A22 .liftr.2
    : {x₀₀ : A00} {x₀₁ : A10} (x₀₂ : A20 x₀₀ x₀₁)
      →⁽ᵉ⁾ sym A22 x₀₂ (sym A22 .trr.1 x₀₂) (A02 .liftr x₀₀) (A12 .liftr x₀₁)
  
  A22 .liftr.2 a20
    : sym A22 a20 (sym A22 .trr.1 a20) (A02 .liftr a00) (A12 .liftr a10)
  
  sym A22 .liftr.1 a20
    : sym A22 a20 (sym A22 .trr.1 a20) (A02 .liftr a00) (A12 .liftr a10)
  
  sym A22 .trr.1 a20
    : A21 (A02 .trr a00) (A12 .trr a10)
  
  A02 .trr a00
    : A01
  
  A12 .trr a10
    : A11
  
  A02 .liftr a00
    : A02 a00 (A02 .trr a00)
  
  A12 .liftr a10
    : A12 a10 (A12 .trr a10)
  
  A22 a02 a12 .trr
    : A20 a00 a10 → A21 a01 a11
  
  A22 a02 a12 .trr a20
    : A21 a01 a11
  
  A22 a02 a12 .liftr a20
    : A22 a02 a12 a20 (A22 a02 a12 .trr a20)
  
  A22 a02 a12 .trl
    : A21 a01 a11 → A20 a00 a10
  
  A22 a02 a12 .trl a21
    : A20 a00 a10
  
  A22 a02 a12 .liftl a21
    : A22 a02 a12 (A22 a02 a12 .trl a21) a21
  
  sym A22 a20 a21 .trr
    : A02 a00 a01 → A12 a10 a11
  
  sym A22 a20 a21 .trr a02
    : A12 a10 a11
  
  sym (sym A22 a20 a21 .liftr a02)
    : A22 a02 (sym A22 a20 a21 .trr a02) a20 a21
  
  sym A22 a20 a21 .trl
    : A12 a10 a11 → A02 a00 a01
  
  sym A22 a20 a21 .trl a12
    : A02 a00 a01
  
  sym (sym A22 a20 a21 .liftl a12)
    : A22 (sym A22 a20 a21 .trl a12) a12 a20 a21
  

  $ narya -v J.ny
   ￫ info[I0000]
   ￮ constant transport defined
  
   ￫ info[I0000]
   ￮ constant concat defined
  
   ￫ info[I0000]
   ￮ constant inverse defined
  
   ￫ info[I0000]
   ￮ constant transport2 defined
  
   ￫ info[I0000]
   ￮ constant refl_transport_1 defined
  
   ￫ info[I0000]
   ￮ constant refl_transport_2 defined
  
   ￫ info[I0000]
   ￮ constant Id2 defined
  
   ￫ info[I0000]
   ￮ constant concat_p1 defined
  
   ￫ info[I0000]
   ￮ constant J defined
  
   ￫ info[I0000]
   ￮ constant Sq defined
  
   ￫ info[I0000]
   ￮ constant conn defined
  
   ￫ info[I0000]
   ￮ constant coconn defined
  
   ￫ info[I0000]
   ￮ constant concat_1p defined
  
   ￫ info[I0000]
   ￮ constant Jβ defined
  

  $ narya -v univalence.ny
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant isContr defined
  
   ￫ info[I0000]
   ￮ constant iscontr_idfrom defined
  
   ￫ info[I0000]
   ￮ constant is11 defined
  
   ￫ info[I0000]
   ￮ constant glue11 defined
  
   ￫ info[I0000]
   ￮ constant univalence defined
  

  $ narya -v bootstrap.ny
   ￫ info[I0000]
   ￮ constant isFibrant defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant eq.trr defined
  
   ￫ info[I0000]
   ￮ constant eq.trr2 defined
  
   ￫ info[I0000]
   ￮ constant rtr defined
  
   ￫ info[I0000]
   ￮ constant Id_eq defined
  
   ￫ info[I0000]
   ￮ constant Id_rtr defined
  
   ￫ info[I0000]
   ￮ constant fib_rtr defined
  
   ￫ info[I0000]
   ￮ constant id_pi_iso defined
  
   ￫ info[I0000]
   ￮ constant fib_pi defined
  
   ￫ info[I0000]
   ￮ constant sym_rtr defined
  
   ￫ info[I0000]
   ￮ constant isBisim defined
  
   ￫ info[I0000]
   ￮ constant Σ defined
  
   ￫ info[I0000]
   ￮ constant isContr defined
  
   ￫ info[I0000]
   ￮ constant is11 defined
  
   ￫ info[I0000]
   ￮ constant is11_Id defined
  
   ￫ info[I0000]
   ￮ constant bisim_of_11 defined
  
   ￫ info[I0000]
   ￮ constant glue_is11 defined
  
   ￫ info[I0000]
   ￮ constant glue_bisim defined
  
   ￫ info[I0000]
   ￮ constant isbisim_rtr defined
  
   ￫ info[I0000]
   ￮ constant fib_any defined
  
   ￫ info[I0000]
   ￮ constant pre_univalence defined
  
   ￫ info[I0000]
   ￮ constant glue_rtr defined
  
   ￫ info[I0000]
   ￮ constant fib_glue defined
  

  $ narya pi.ny
  B₂ (A₂ .liftl a₁) .trr (f₀ (A₂ .trl a₁))
    : B₁ a₁
  
  B₂ (A₂ .liftl a₁) .trr (f₀ (A₂ .trl a₁))
    : B₁ a₁
  
  B₂ (A₂ .liftr a₀) .trl (f₁ (A₂ .trr a₀))
    : B₀ a₀
  
  B₂ (A₂ .liftr a₀) .trl (f₁ (A₂ .trr a₀))
    : B₀ a₀
  
  B₂⁽¹ᵉ⁾ (sym (A₂⁽ᵉ¹⁾ a₂ (A₂ .liftl a₁) .liftl (refl a₁)))
      (ap f₀ (A₂⁽ᵉ¹⁾ a₂ (A₂ .liftl a₁) .trl (refl a₁)))
      (B₂⁽¹ᵉ⁾ (A₂⁽¹ᵉ⁾ .liftl.1 (refl a₁))
       .trr.1 (ap f₀ (A₂⁽¹ᵉ⁾ .trl.1 (refl a₁))))
    .trl (B₂ (A₂ .liftl a₁) .liftr (f₀ (A₂ .trl a₁)))
    : B₂ a₂ (f₀ a₀) (B₂ (A₂ .liftl a₁) .trr (f₀ (A₂ .trl a₁)))
  
  B₂⁽¹ᵉ⁾ (sym (A₂⁽ᵉ¹⁾ a₂ (A₂ .liftl a₁) .liftl (refl a₁)))
      (ap f₀ (A₂⁽ᵉ¹⁾ a₂ (A₂ .liftl a₁) .trl (refl a₁)))
      (B₂⁽¹ᵉ⁾ (A₂⁽¹ᵉ⁾ .liftl.1 (refl a₁))
       .trr.1 (ap f₀ (A₂⁽¹ᵉ⁾ .trl.1 (refl a₁))))
    .trl (B₂ (A₂ .liftl a₁) .liftr (f₀ (A₂ .trl a₁)))
    : B₂ a₂ (f₀ a₀) (B₂ (A₂ .liftl a₁) .trr (f₀ (A₂ .trl a₁)))
  
  B₂⁽¹ᵉ⁾ (sym (A₂⁽ᵉ¹⁾ a₂ (A₂ .liftr a₀) .liftr (refl a₀)))
      (B₂⁽¹ᵉ⁾ (A₂⁽¹ᵉ⁾ .liftr.1 (refl a₀))
       .trl.1 (ap f₁ (A₂⁽¹ᵉ⁾ .trr.1 (refl a₀))))
      (ap f₁ (A₂⁽ᵉ¹⁾ a₂ (A₂ .liftr a₀) .trr (refl a₀)))
    .trl (B₂ (A₂ .liftr a₀) .liftl (f₁ (A₂ .trr a₀)))
    : B₂ a₂ (B₂ (A₂ .liftr a₀) .trl (f₁ (A₂ .trr a₀))) (f₁ a₁)
  
  B₂⁽¹ᵉ⁾ (sym (A₂⁽ᵉ¹⁾ a₂ (A₂ .liftr a₀) .liftr (refl a₀)))
      (B₂⁽¹ᵉ⁾ (A₂⁽¹ᵉ⁾ .liftr.1 (refl a₀))
       .trl.1 (ap f₁ (A₂⁽¹ᵉ⁾ .trr.1 (refl a₀))))
      (ap f₁ (A₂⁽ᵉ¹⁾ a₂ (A₂ .liftr a₀) .trr (refl a₀)))
    .trl (B₂ (A₂ .liftr a₀) .liftl (f₁ (A₂ .trr a₀)))
    : B₂ a₂ (B₂ (A₂ .liftr a₀) .trl (f₁ (A₂ .trr a₀))) (f₁ a₁)
  

  $ narya -display-size ∞ pi2.ny
  B22 (A22 (A02 .liftl a01) (A12 .liftl a11) .liftl a21)
      (f02 (A02 .liftl a01)) (f12 (A12 .liftl a11))
    .trr (f20 (A22 (A02 .liftl a01) (A12 .liftl a11) .trl a21))
    : B21 a21 (f01 a01) (f11 a11)
  
  B22 (A22 (A02 .liftl a01) (A12 .liftl a11) .liftl a21)
      (f02 (A02 .liftl a01)) (f12 (A12 .liftl a11))
    .trr (f20 (A22 (A02 .liftl a01) (A12 .liftl a11) .trl a21))
    : B21 a21 (f01 a01) (f11 a11)
  
  B22 (A22 (A02 .liftr a00) (A12 .liftr a10) .liftr a20)
      (f02 (A02 .liftr a00)) (f12 (A12 .liftr a10))
    .trl (f21 (A22 (A02 .liftr a00) (A12 .liftr a10) .trr a20))
    : B20 a20 (f00 a00) (f10 a10)
  
  B22 (A22 (A02 .liftr a00) (A12 .liftr a10) .liftr a20)
      (f02 (A02 .liftr a00)) (f12 (A12 .liftr a10))
    .trl (f21 (A22 (A02 .liftr a00) (A12 .liftr a10) .trr a20))
    : B20 a20 (f00 a00) (f10 a10)
  
  B22⁽¹²ᵉ⁾
      (A22⁽¹²ᵉ⁾ (sym (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01) .liftl (refl a01)))
           (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11) .liftr a12)
           (A20⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01) .trl (refl a01))
                (Id A10 .liftr a10)
            .liftr a20) (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .liftr a21)
       .liftr a22)
      (f02⁽¹ᵉ⁾ (sym (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01) .liftl (refl a01))))
      (f12⁽¹ᵉ⁾ (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11) .liftr a12))
      (ap f20
         (A20⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01) .trl (refl a01))
              (Id A10 .liftr a10)
          .liftr a20))
      (B22⁽¹²ᵉ⁾
           (A22⁽¹²ᵉ⁾ (A02⁽¹ᵉ⁾ .liftl.1 (refl a01))
                (A12⁽¹ᵉ⁾ .liftl.1 (Id A11 .liftr a11))
            .liftl.1 (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .liftr a21))
           (f02⁽¹ᵉ⁾ (A02⁽¹ᵉ⁾ .liftl.1 (refl a01)))
           (f12⁽¹ᵉ⁾ (A12⁽¹ᵉ⁾ .liftl.1 (Id A11 .liftr a11)))
       .trr.1
         (ap f20
            (A22⁽¹²ᵉ⁾ (A02⁽¹ᵉ⁾ .liftl.1 (refl a01))
                 (A12⁽¹ᵉ⁾ .liftl.1 (Id A11 .liftr a11))
             .trl.1 (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .liftr a21))))
    .trl
      (B22⁽¹²ᵉ⁾
           (A22⁽¹²ᵉ⁾ (Id A02 .liftl.1 (refl a01))
                (sym
                   (A12⁽ᵉ¹⁾
                        (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                         .trr a12) (A12 .liftl (Id A11 .trr a11))
                    .liftl (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))))
                (A20⁽¹ᵉ⁾ (Id A02 .trl.1 (refl a01))
                     (A12⁽ᵉ¹⁾
                          (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                           .trr a12) (A12 .liftl (Id A11 .trr a11))
                      .trl (A11⁽ᵉᵉ⁾ .trr.1 (refl a11)))
                 .liftr
                   (A20⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01) .trl (refl a01))
                        (Id A10 .liftr a10)
                    .trr a20))
                (A21⁽¹ᵉ⁾ (refl a01) (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))
                 .liftr (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .trr a21))
            .liftr
              (A22⁽¹²ᵉ⁾
                   (sym (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01) .liftl (refl a01)))
                   (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                    .liftr a12)
                   (A20⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01) .trl (refl a01))
                        (Id A10 .liftr a10)
                    .liftr a20)
                   (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .liftr a21)
               .trr a22)) (f02⁽¹ᵉ⁾ (Id A02 .liftl.1 (refl a01)))
           (f12⁽¹ᵉ⁾
              (sym
                 (A12⁽ᵉ¹⁾
                      (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                       .trr a12) (A12 .liftl (Id A11 .trr a11))
                  .liftl (A11⁽ᵉᵉ⁾ .trr.1 (refl a11)))))
           (ap f20
              (A20⁽¹ᵉ⁾ (Id A02 .trl.1 (refl a01))
                   (A12⁽ᵉ¹⁾
                        (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                         .trr a12) (A12 .liftl (Id A11 .trr a11))
                    .trl (A11⁽ᵉᵉ⁾ .trr.1 (refl a11)))
               .liftr
                 (A20⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01) .trl (refl a01))
                      (Id A10 .liftr a10)
                  .trr a20)))
           (B22⁽¹²ᵉ⁾
                (A22⁽¹²ᵉ⁾ (Id A02 .liftl.1 (refl a01))
                     (A12⁽¹ᵉ⁾ .liftl.1 (A11⁽ᵉᵉ⁾ .trr.1 (refl a11)))
                 .liftl.1
                   (A21⁽¹ᵉ⁾ (refl a01) (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))
                    .liftr (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .trr a21)))
                (f02⁽¹ᵉ⁾ (Id A02 .liftl.1 (refl a01)))
                (f12⁽¹ᵉ⁾ (A12⁽¹ᵉ⁾ .liftl.1 (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))))
            .trr.1
              (ap f20
                 (A22⁽¹²ᵉ⁾ (Id A02 .liftl.1 (refl a01))
                      (A12⁽¹ᵉ⁾ .liftl.1 (A11⁽ᵉᵉ⁾ .trr.1 (refl a11)))
                  .trl.1
                    (A21⁽¹ᵉ⁾ (refl a01) (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))
                     .liftr (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .trr a21)))))
       .trl
         (B22⁽¹²ᵉ⁾
              (sym
                 (A22⁽ᵉ¹⁾ (sym (Id A02 .liftl.1 (refl a01)))
                      (sym (Id A12 .liftl.1 (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))))
                      (A22⁽¹²ᵉ⁾ (Id A02 .liftl.1 (refl a01))
                           (sym
                              (A12⁽ᵉ¹⁾
                                   (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                        (Id A11 .liftr a11)
                                    .trr a12) (A12 .liftl (Id A11 .trr a11))
                               .liftl (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))))
                           (A20⁽¹ᵉ⁾ (Id A02 .trl.1 (refl a01))
                                (A12⁽ᵉ¹⁾
                                     (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                          (Id A11 .liftr a11)
                                      .trr a12)
                                     (A12 .liftl (Id A11 .trr a11))
                                 .trl (A11⁽ᵉᵉ⁾ .trr.1 (refl a11)))
                            .liftr
                              (A20⁽¹ᵉ⁾
                                   (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01)
                                    .trl (refl a01)) (Id A10 .liftr a10)
                               .trr a20))
                           (A21⁽¹ᵉ⁾ (refl a01) (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))
                            .liftr
                              (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11)
                               .trr a21))
                       .trr
                         (A22⁽¹²ᵉ⁾
                              (sym
                                 (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01)
                                  .liftl (refl a01)))
                              (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                   (Id A11 .liftr a11)
                               .liftr a12)
                              (A20⁽¹ᵉ⁾
                                   (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01)
                                    .trl (refl a01)) (Id A10 .liftr a10)
                               .liftr a20)
                              (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11)
                               .liftr a21)
                          .trr a22))
                      (A22 (A02 .liftl a01) (A12 .liftl (Id A11 .trr a11))
                       .liftl
                         (A21⁽¹ᵉ⁾ (refl a01) (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))
                          .trr
                            (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .trr a21)))
                  .liftl
                    (A21⁽¹ᵉᵉ⁾ a01⁽ᵉᵉ⁾ (A11⁽ᵉᵉᵉ⁾ .trr.1 a11⁽ᵉᵉ⁾)
                     .trr.1
                       (A21⁽¹ᵉᵉ⁾ a01⁽ᵉᵉ⁾ (A11⁽ᵉᵉ⁾ .liftr.1 (refl a11))
                        .trr.1 (refl a21)))))
              (f02⁽¹ᵉ⁾ (Id A02 .liftl.1 (refl a01)))
              (f12⁽¹ᵉ⁾ (Id A12 .liftl.1 (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))))
              (ap f20
                 (A22⁽ᵉ¹⁾ (sym (Id A02 .liftl.1 (refl a01)))
                      (sym (Id A12 .liftl.1 (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))))
                      (A22⁽¹²ᵉ⁾ (Id A02 .liftl.1 (refl a01))
                           (sym
                              (A12⁽ᵉ¹⁾
                                   (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                        (Id A11 .liftr a11)
                                    .trr a12) (A12 .liftl (Id A11 .trr a11))
                               .liftl (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))))
                           (A20⁽¹ᵉ⁾ (Id A02 .trl.1 (refl a01))
                                (A12⁽ᵉ¹⁾
                                     (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                          (Id A11 .liftr a11)
                                      .trr a12)
                                     (A12 .liftl (Id A11 .trr a11))
                                 .trl (A11⁽ᵉᵉ⁾ .trr.1 (refl a11)))
                            .liftr
                              (A20⁽¹ᵉ⁾
                                   (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01)
                                    .trl (refl a01)) (Id A10 .liftr a10)
                               .trr a20))
                           (A21⁽¹ᵉ⁾ (refl a01) (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))
                            .liftr
                              (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11)
                               .trr a21))
                       .trr
                         (A22⁽¹²ᵉ⁾
                              (sym
                                 (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01)
                                  .liftl (refl a01)))
                              (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                   (Id A11 .liftr a11)
                               .liftr a12)
                              (A20⁽¹ᵉ⁾
                                   (A02⁽ᵉ¹⁾ a02 (A02 .liftl a01)
                                    .trl (refl a01)) (Id A10 .liftr a10)
                               .liftr a20)
                              (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11)
                               .liftr a21)
                          .trr a22))
                      (A22 (A02 .liftl a01) (A12 .liftl (Id A11 .trr a11))
                       .liftl
                         (A21⁽¹ᵉ⁾ (refl a01) (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))
                          .trr
                            (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .trr a21)))
                  .trl
                    (A21⁽¹ᵉᵉ⁾ a01⁽ᵉᵉ⁾ (A11⁽ᵉᵉᵉ⁾ .trr.1 a11⁽ᵉᵉ⁾)
                     .trr.1
                       (A21⁽¹ᵉᵉ⁾ a01⁽ᵉᵉ⁾ (A11⁽ᵉᵉ⁾ .liftr.1 (refl a11))
                        .trr.1 (refl a21)))))
              (B22⁽¹²ᵉ⁾
                   (A22⁽¹ᵉ⁾ (Id A02 .liftl.1 (refl a01))
                        (Id A12 .liftl.1 (A11⁽ᵉᵉ⁾ .trr.1 (refl a11)))
                    .liftl.1
                      (A21⁽¹ᵉᵉ⁾ a01⁽ᵉᵉ⁾ (A11⁽ᵉᵉᵉ⁾ .trr.1 a11⁽ᵉᵉ⁾)
                       .trr.1
                         (A21⁽¹ᵉᵉ⁾ a01⁽ᵉᵉ⁾ (A11⁽ᵉᵉ⁾ .liftr.1 (refl a11))
                          .trr.1 (refl a21))))
                   (f02⁽¹ᵉ⁾ (Id A02 .liftl.1 (refl a01)))
                   (f12⁽¹ᵉ⁾ (Id A12 .liftl.1 (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))))
               .trr.1
                 (ap f20
                    (A22⁽¹ᵉ⁾ (Id A02 .liftl.1 (refl a01))
                         (Id A12 .liftl.1 (A11⁽ᵉᵉ⁾ .trr.1 (refl a11)))
                     .trl.1
                       (A21⁽¹ᵉᵉ⁾ a01⁽ᵉᵉ⁾ (A11⁽ᵉᵉᵉ⁾ .trr.1 a11⁽ᵉᵉ⁾)
                        .trr.1
                          (A21⁽¹ᵉᵉ⁾ a01⁽ᵉᵉ⁾ (A11⁽ᵉᵉ⁾ .liftr.1 (refl a11))
                           .trr.1 (refl a21))))))
          .trl
            (B22
                 (A22 (A02 .liftl a01) (A12 .liftl (Id A11 .trr a11))
                  .liftl
                    (A21⁽¹ᵉ⁾ (refl a01) (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))
                     .trr (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .trr a21)))
                 (f02 (A02 .liftl a01)) (f12 (A12 .liftl (Id A11 .trr a11)))
             .liftr
               (f20
                  (A22 (A02 .liftl a01) (A12 .liftl (Id A11 .trr a11))
                   .trl
                     (A21⁽¹ᵉ⁾ (refl a01) (A11⁽ᵉᵉ⁾ .trr.1 (refl a11))
                      .trr (A21⁽¹ᵉ⁾ (refl a01) (Id A11 .liftr a11) .trr a21)))))))
    : B22 a22 (f02 a02) (f12 a12) (f20 a20)
        (B22 (A22 (A02 .liftl a01) (A12 .liftl a11) .liftl a21)
             (f02 (A02 .liftl a01)) (f12 (A12 .liftl a11))
         .trr (f20 (A22 (A02 .liftl a01) (A12 .liftl a11) .trl a21)))
  
  B22⁽¹²ᵉ⁾
      (A22⁽¹²ᵉ⁾ (sym (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00) .liftr (refl a00)))
           (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11) .liftr a12)
           (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .liftr a20)
           (A21⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00) .trr (refl a00))
                (Id A11 .liftr a11)
            .liftr a21)
       .liftr a22)
      (f02⁽¹ᵉ⁾ (sym (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00) .liftr (refl a00))))
      (f12⁽¹ᵉ⁾ (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11) .liftr a12))
      (B22⁽¹²ᵉ⁾
           (A22⁽¹²ᵉ⁾ (A02⁽¹ᵉ⁾ .liftr.1 (refl a00))
                (A12⁽¹ᵉ⁾ .liftr.1 (Id A10 .liftr a10))
            .liftr.1 (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .liftr a20))
           (f02⁽¹ᵉ⁾ (A02⁽¹ᵉ⁾ .liftr.1 (refl a00)))
           (f12⁽¹ᵉ⁾ (A12⁽¹ᵉ⁾ .liftr.1 (Id A10 .liftr a10)))
       .trl.1
         (ap f21
            (A22⁽¹²ᵉ⁾ (A02⁽¹ᵉ⁾ .liftr.1 (refl a00))
                 (A12⁽¹ᵉ⁾ .liftr.1 (Id A10 .liftr a10))
             .trr.1 (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .liftr a20))))
      (ap f21
         (A21⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00) .trr (refl a00))
              (Id A11 .liftr a11)
          .liftr a21))
    .trl
      (B22⁽¹²ᵉ⁾
           (A22⁽¹²ᵉ⁾ (Id A02 .liftr.1 (refl a00))
                (sym
                   (A12⁽ᵉ¹⁾
                        (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                         .trr a12) (A12 .liftr (Id A10 .trr a10))
                    .liftr (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))))
                (A20⁽¹ᵉ⁾ (refl a00) (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))
                 .liftr (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .trr a20))
                (A21⁽¹ᵉ⁾ (Id A02 .trr.1 (refl a00))
                     (A12⁽ᵉ¹⁾
                          (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                           .trr a12) (A12 .liftr (Id A10 .trr a10))
                      .trr (A10⁽ᵉᵉ⁾ .trr.1 (refl a10)))
                 .liftr
                   (A21⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00) .trr (refl a00))
                        (Id A11 .liftr a11)
                    .trr a21))
            .liftr
              (A22⁽¹²ᵉ⁾
                   (sym (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00) .liftr (refl a00)))
                   (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                    .liftr a12)
                   (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .liftr a20)
                   (A21⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00) .trr (refl a00))
                        (Id A11 .liftr a11)
                    .liftr a21)
               .trr a22)) (f02⁽¹ᵉ⁾ (Id A02 .liftr.1 (refl a00)))
           (f12⁽¹ᵉ⁾
              (sym
                 (A12⁽ᵉ¹⁾
                      (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                       .trr a12) (A12 .liftr (Id A10 .trr a10))
                  .liftr (A10⁽ᵉᵉ⁾ .trr.1 (refl a10)))))
           (B22⁽¹²ᵉ⁾
                (A22⁽¹²ᵉ⁾ (Id A02 .liftr.1 (refl a00))
                     (A12⁽¹ᵉ⁾ .liftr.1 (A10⁽ᵉᵉ⁾ .trr.1 (refl a10)))
                 .liftr.1
                   (A20⁽¹ᵉ⁾ (refl a00) (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))
                    .liftr (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .trr a20)))
                (f02⁽¹ᵉ⁾ (Id A02 .liftr.1 (refl a00)))
                (f12⁽¹ᵉ⁾ (A12⁽¹ᵉ⁾ .liftr.1 (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))))
            .trl.1
              (ap f21
                 (A22⁽¹²ᵉ⁾ (Id A02 .liftr.1 (refl a00))
                      (A12⁽¹ᵉ⁾ .liftr.1 (A10⁽ᵉᵉ⁾ .trr.1 (refl a10)))
                  .trr.1
                    (A20⁽¹ᵉ⁾ (refl a00) (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))
                     .liftr (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .trr a20)))))
           (ap f21
              (A21⁽¹ᵉ⁾ (Id A02 .trr.1 (refl a00))
                   (A12⁽ᵉ¹⁾
                        (A12⁽¹ᵉ⁾ (Id A10 .liftr a10) (Id A11 .liftr a11)
                         .trr a12) (A12 .liftr (Id A10 .trr a10))
                    .trr (A10⁽ᵉᵉ⁾ .trr.1 (refl a10)))
               .liftr
                 (A21⁽¹ᵉ⁾ (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00) .trr (refl a00))
                      (Id A11 .liftr a11)
                  .trr a21)))
       .trl
         (B22⁽¹²ᵉ⁾
              (sym
                 (A22⁽ᵉ¹⁾ (sym (Id A02 .liftr.1 (refl a00)))
                      (sym (Id A12 .liftr.1 (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))))
                      (A22⁽¹²ᵉ⁾ (Id A02 .liftr.1 (refl a00))
                           (sym
                              (A12⁽ᵉ¹⁾
                                   (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                        (Id A11 .liftr a11)
                                    .trr a12) (A12 .liftr (Id A10 .trr a10))
                               .liftr (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))))
                           (A20⁽¹ᵉ⁾ (refl a00) (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))
                            .liftr
                              (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10)
                               .trr a20))
                           (A21⁽¹ᵉ⁾ (Id A02 .trr.1 (refl a00))
                                (A12⁽ᵉ¹⁾
                                     (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                          (Id A11 .liftr a11)
                                      .trr a12)
                                     (A12 .liftr (Id A10 .trr a10))
                                 .trr (A10⁽ᵉᵉ⁾ .trr.1 (refl a10)))
                            .liftr
                              (A21⁽¹ᵉ⁾
                                   (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00)
                                    .trr (refl a00)) (Id A11 .liftr a11)
                               .trr a21))
                       .trr
                         (A22⁽¹²ᵉ⁾
                              (sym
                                 (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00)
                                  .liftr (refl a00)))
                              (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                   (Id A11 .liftr a11)
                               .liftr a12)
                              (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10)
                               .liftr a20)
                              (A21⁽¹ᵉ⁾
                                   (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00)
                                    .trr (refl a00)) (Id A11 .liftr a11)
                               .liftr a21)
                          .trr a22))
                      (A22 (A02 .liftr a00) (A12 .liftr (Id A10 .trr a10))
                       .liftr
                         (A20⁽¹ᵉ⁾ (refl a00) (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))
                          .trr
                            (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .trr a20)))
                  .liftr
                    (A20⁽¹ᵉᵉ⁾ a00⁽ᵉᵉ⁾ (A10⁽ᵉᵉᵉ⁾ .trr.1 a10⁽ᵉᵉ⁾)
                     .trr.1
                       (A20⁽¹ᵉᵉ⁾ a00⁽ᵉᵉ⁾ (A10⁽ᵉᵉ⁾ .liftr.1 (refl a10))
                        .trr.1 (refl a20)))))
              (f02⁽¹ᵉ⁾ (Id A02 .liftr.1 (refl a00)))
              (f12⁽¹ᵉ⁾ (Id A12 .liftr.1 (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))))
              (B22⁽¹²ᵉ⁾
                   (A22⁽¹ᵉ⁾ (Id A02 .liftr.1 (refl a00))
                        (Id A12 .liftr.1 (A10⁽ᵉᵉ⁾ .trr.1 (refl a10)))
                    .liftr.1
                      (A20⁽¹ᵉᵉ⁾ a00⁽ᵉᵉ⁾ (A10⁽ᵉᵉᵉ⁾ .trr.1 a10⁽ᵉᵉ⁾)
                       .trr.1
                         (A20⁽¹ᵉᵉ⁾ a00⁽ᵉᵉ⁾ (A10⁽ᵉᵉ⁾ .liftr.1 (refl a10))
                          .trr.1 (refl a20))))
                   (f02⁽¹ᵉ⁾ (Id A02 .liftr.1 (refl a00)))
                   (f12⁽¹ᵉ⁾ (Id A12 .liftr.1 (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))))
               .trl.1
                 (ap f21
                    (A22⁽¹ᵉ⁾ (Id A02 .liftr.1 (refl a00))
                         (Id A12 .liftr.1 (A10⁽ᵉᵉ⁾ .trr.1 (refl a10)))
                     .trr.1
                       (A20⁽¹ᵉᵉ⁾ a00⁽ᵉᵉ⁾ (A10⁽ᵉᵉᵉ⁾ .trr.1 a10⁽ᵉᵉ⁾)
                        .trr.1
                          (A20⁽¹ᵉᵉ⁾ a00⁽ᵉᵉ⁾ (A10⁽ᵉᵉ⁾ .liftr.1 (refl a10))
                           .trr.1 (refl a20))))))
              (ap f21
                 (A22⁽ᵉ¹⁾ (sym (Id A02 .liftr.1 (refl a00)))
                      (sym (Id A12 .liftr.1 (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))))
                      (A22⁽¹²ᵉ⁾ (Id A02 .liftr.1 (refl a00))
                           (sym
                              (A12⁽ᵉ¹⁾
                                   (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                        (Id A11 .liftr a11)
                                    .trr a12) (A12 .liftr (Id A10 .trr a10))
                               .liftr (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))))
                           (A20⁽¹ᵉ⁾ (refl a00) (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))
                            .liftr
                              (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10)
                               .trr a20))
                           (A21⁽¹ᵉ⁾ (Id A02 .trr.1 (refl a00))
                                (A12⁽ᵉ¹⁾
                                     (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                          (Id A11 .liftr a11)
                                      .trr a12)
                                     (A12 .liftr (Id A10 .trr a10))
                                 .trr (A10⁽ᵉᵉ⁾ .trr.1 (refl a10)))
                            .liftr
                              (A21⁽¹ᵉ⁾
                                   (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00)
                                    .trr (refl a00)) (Id A11 .liftr a11)
                               .trr a21))
                       .trr
                         (A22⁽¹²ᵉ⁾
                              (sym
                                 (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00)
                                  .liftr (refl a00)))
                              (A12⁽¹ᵉ⁾ (Id A10 .liftr a10)
                                   (Id A11 .liftr a11)
                               .liftr a12)
                              (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10)
                               .liftr a20)
                              (A21⁽¹ᵉ⁾
                                   (A02⁽ᵉ¹⁾ a02 (A02 .liftr a00)
                                    .trr (refl a00)) (Id A11 .liftr a11)
                               .liftr a21)
                          .trr a22))
                      (A22 (A02 .liftr a00) (A12 .liftr (Id A10 .trr a10))
                       .liftr
                         (A20⁽¹ᵉ⁾ (refl a00) (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))
                          .trr
                            (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .trr a20)))
                  .trr
                    (A20⁽¹ᵉᵉ⁾ a00⁽ᵉᵉ⁾ (A10⁽ᵉᵉᵉ⁾ .trr.1 a10⁽ᵉᵉ⁾)
                     .trr.1
                       (A20⁽¹ᵉᵉ⁾ a00⁽ᵉᵉ⁾ (A10⁽ᵉᵉ⁾ .liftr.1 (refl a10))
                        .trr.1 (refl a20)))))
          .trl
            (B22
                 (A22 (A02 .liftr a00) (A12 .liftr (Id A10 .trr a10))
                  .liftr
                    (A20⁽¹ᵉ⁾ (refl a00) (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))
                     .trr (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .trr a20)))
                 (f02 (A02 .liftr a00)) (f12 (A12 .liftr (Id A10 .trr a10)))
             .liftl
               (f21
                  (A22 (A02 .liftr a00) (A12 .liftr (Id A10 .trr a10))
                   .trr
                     (A20⁽¹ᵉ⁾ (refl a00) (A10⁽ᵉᵉ⁾ .trr.1 (refl a10))
                      .trr (A20⁽¹ᵉ⁾ (refl a00) (Id A10 .liftr a10) .trr a20)))))))
    : B22 a22 (f02 a02) (f12 a12)
        (B22 (A22 (A02 .liftr a00) (A12 .liftr a10) .liftr a20)
             (f02 (A02 .liftr a00)) (f12 (A12 .liftr a10))
         .trl (f21 (A22 (A02 .liftr a00) (A12 .liftr a10) .trr a20)))
        (f21 a21)
  

  $ narya sigma.ny
  Σ⁽ᵉ⁾ A₂ B₂ .trr u₀
    : Σ A₁ B₁
  
  A₂ .trr (u₀ .fst)
    : A₁
  
  A₂ .trr (u₀ .fst)
    : A₁
  
  B₂ (A₂ .liftr (u₀ .fst)) .trr (u₀ .snd)
    : B₁ (A₂ .trr (u₀ .fst))
  
  B₂ (A₂ .liftr (u₀ .fst)) .trr (u₀ .snd)
    : B₁ (A₂ .trr (u₀ .fst))
  
  Σ⁽ᵉ⁾ A₂ B₂ .liftr u₀
    : Σ⁽ᵉ⁾ A₂ B₂ u₀ (Σ⁽ᵉ⁾ A₂ B₂ .trr u₀)
  
  A₂ .liftr (u₀ .fst)
    : A₂ (u₀ .fst) (A₂ .trr (u₀ .fst))
  
  A₂ .liftr (u₀ .fst)
    : A₂ (u₀ .fst) (A₂ .trr (u₀ .fst))
  
  B₂ (A₂ .liftr (u₀ .fst)) .liftr (u₀ .snd)
    : B₂ (A₂ .liftr (u₀ .fst)) (u₀ .snd)
        (B₂ (A₂ .liftr (u₀ .fst)) .trr (u₀ .snd))
  
  B₂ (A₂ .liftr (u₀ .fst)) .liftr (u₀ .snd)
    : B₂ (A₂ .liftr (u₀ .fst)) (u₀ .snd)
        (B₂ (A₂ .liftr (u₀ .fst)) .trr (u₀ .snd))
  
  Σ⁽ᵉ⁾ A₂ B₂ .trl u₁
    : Σ A₀ B₀
  
  A₂ .trl (u₁ .fst)
    : A₀
  
  B₂ (A₂ .liftl (u₁ .fst)) .trl (u₁ .snd)
    : B₀ (A₂ .trl (u₁ .fst))
  
  Σ⁽ᵉ⁾ A₂ B₂ .liftl u₁
    : Σ⁽ᵉ⁾ A₂ B₂ (Σ⁽ᵉ⁾ A₂ B₂ .trl u₁) u₁
  
  A₂ .liftl (u₁ .fst)
    : A₂ (A₂ .trl (u₁ .fst)) (u₁ .fst)
  
  B₂ (A₂ .liftl (u₁ .fst)) .liftl (u₁ .snd)
    : B₂ (A₂ .liftl (u₁ .fst)) (B₂ (A₂ .liftl (u₁ .fst)) .trl (u₁ .snd))
        (u₁ .snd)
  

  $ narya sigma2.ny
  A22 .trr.1 (u02 .fst)
    : A12 (A20 .trr (u00 .fst)) (A21 .trr (u01 .fst))
  
  sym A22 .trr.1 (u20 .fst)
    : A21 (A02 .trr (u00 .fst)) (A12 .trr (u10 .fst))
  
  Σ⁽ᵉᵉ⁾ A22 B22 u02 u12 .trr u20
    : Σ⁽ᵉ⁾ A21 B21 u01 u11
  
  A22 (u02 .fst) (u12 .fst) .trr (u20 .fst)
    : A21 (u01 .fst) (u11 .fst)
  
  B22 (A22 (u02 .fst) (u12 .fst) .liftr (u20 .fst)) (u02 .snd) (u12 .snd)
    .trr (u20 .snd)
    : B21 (A22 (u02 .fst) (u12 .fst) .trr (u20 .fst)) (u01 .snd) (u11 .snd)
  
  Σ⁽ᵉᵉ⁾ A22 B22 u02 u12 .liftr u20
    : Σ⁽ᵉᵉ⁾ A22 B22 u02 u12 u20 (Σ⁽ᵉᵉ⁾ A22 B22 u02 u12 .trr u20)
  
  A22 (u02 .fst) (u12 .fst) .liftr (u20 .fst)
    : A22 (u02 .fst) (u12 .fst) (u20 .fst)
        (A22 (u02 .fst) (u12 .fst) .trr (u20 .fst))
  
  B22 (A22 (u02 .fst) (u12 .fst) .liftr (u20 .fst)) (u02 .snd) (u12 .snd)
    .liftr (u20 .snd)
    : B22 (A22 (u02 .fst) (u12 .fst) .liftr (u20 .fst)) (u02 .snd) (u12 .snd)
        (u20 .snd)
        (B22 (A22 (u02 .fst) (u12 .fst) .liftr (u20 .fst)) (u02 .snd)
             (u12 .snd)
         .trr (u20 .snd))
  
  Σ⁽ᵉᵉ⁾ A22 B22 u02 u12 .trl u21
    : Σ⁽ᵉ⁾ A20 B20 u00 u10
  
  A22 (u02 .fst) (u12 .fst) .trl (u21 .fst)
    : A20 (u00 .fst) (u10 .fst)
  
  B22 (A22 (u02 .fst) (u12 .fst) .liftl (u21 .fst)) (u02 .snd) (u12 .snd)
    .trl (u21 .snd)
    : B20 (A22 (u02 .fst) (u12 .fst) .trl (u21 .fst)) (u00 .snd) (u10 .snd)
  
  Σ⁽ᵉᵉ⁾ A22 B22 u02 u12 .liftl u21
    : Σ⁽ᵉᵉ⁾ A22 B22 u02 u12 (Σ⁽ᵉᵉ⁾ A22 B22 u02 u12 .trl u21) u21
  
  A22 (u02 .fst) (u12 .fst) .liftl (u21 .fst)
    : A22 (u02 .fst) (u12 .fst) (A22 (u02 .fst) (u12 .fst) .trl (u21 .fst))
        (u21 .fst)
  
  B22 (A22 (u02 .fst) (u12 .fst) .liftl (u21 .fst)) (u02 .snd) (u12 .snd)
    .liftl (u21 .snd)
    : B22 (A22 (u02 .fst) (u12 .fst) .liftl (u21 .fst)) (u02 .snd) (u12 .snd)
        (B22 (A22 (u02 .fst) (u12 .fst) .liftl (u21 .fst)) (u02 .snd)
             (u12 .snd)
         .trl (u21 .snd)) (u21 .snd)
  

  $ narya sigma3.ny
  Σ⁽ᵉᵉᵉ⁾ A222 B222 u022 u122 u202 u212 .trr u220
    : Σ⁽ᵉᵉ⁾ A221 B221 u021 u121 u201 u211
  
  A222 (u022 .fst) (u122 .fst) (u202 .fst) (u212 .fst) .trr (u220 .fst)
    : A221 (u021 .fst) (u121 .fst) (u201 .fst) (u211 .fst)
  
  B222
      (A222 (u022 .fst) (u122 .fst) (u202 .fst) (u212 .fst)
       .liftr (u220 .fst)) (u022 .snd) (u122 .snd) (u202 .snd) (u212 .snd)
    .trr (u220 .snd)
    : B221
        (A222 (u022 .fst) (u122 .fst) (u202 .fst) (u212 .fst)
         .trr (u220 .fst)) (u021 .snd) (u121 .snd) (u201 .snd) (u211 .snd)
  
  Σ⁽ᵉᵉᵉ⁾ A222 B222 u022 u122 u202 u212 .liftr u220
    : Σ⁽ᵉᵉᵉ⁾ A222 B222 u022 u122 u202 u212 u220
        (Σ⁽ᵉᵉᵉ⁾ A222 B222 u022 u122 u202 u212 .trr u220)
  
  Σ⁽ᵉᵉᵉ⁾ A222 B222 u022 u122 u202 u212 .trl u221
    : Σ⁽ᵉᵉ⁾ A220 B220 u020 u120 u200 u210
  
  Σ⁽ᵉᵉᵉ⁾ A222 B222 u022 u122 u202 u212 .liftl u221
    : Σ⁽ᵉᵉᵉ⁾ A222 B222 u022 u122 u202 u212
        (Σ⁽ᵉᵉᵉ⁾ A222 B222 u022 u122 u202 u212 .trl u221) u221
  

  $ narya 3sigma.ny
  Σ3⁽ᵉ⁾ A₂ B₂ C₂ .trr u₀
    : Σ3 A₁ B₁ C₁
  
  A₂ .trr (u₀ .fst)
    : A₁
  
  B₂ (A₂ .liftr (u₀ .fst)) .trr (u₀ .snd)
    : B₁ (A₂ .trr (u₀ .fst))
  
  C₂ (A₂ .liftr (u₀ .fst)) (B₂ (A₂ .liftr (u₀ .fst)) .liftr (u₀ .snd))
    .trr (u₀ .thd)
    : C₁ (A₂ .trr (u₀ .fst)) (B₂ (A₂ .liftr (u₀ .fst)) .trr (u₀ .snd))
  
  Σ3⁽ᵉ⁾ A₂ B₂ C₂ .liftr u₀
    : Σ3⁽ᵉ⁾ A₂ B₂ C₂ u₀ (Σ3⁽ᵉ⁾ A₂ B₂ C₂ .trr u₀)
  
  A₂ .liftr (u₀ .fst)
    : A₂ (u₀ .fst) (A₂ .trr (u₀ .fst))
  
  B₂ (A₂ .liftr (u₀ .fst)) .liftr (u₀ .snd)
    : B₂ (A₂ .liftr (u₀ .fst)) (u₀ .snd)
        (B₂ (A₂ .liftr (u₀ .fst)) .trr (u₀ .snd))
  
  C₂ (A₂ .liftr (u₀ .fst)) (B₂ (A₂ .liftr (u₀ .fst)) .liftr (u₀ .snd))
    .liftr (u₀ .thd)
    : C₂ (A₂ .liftr (u₀ .fst)) (B₂ (A₂ .liftr (u₀ .fst)) .liftr (u₀ .snd))
        (u₀ .thd)
        (C₂ (A₂ .liftr (u₀ .fst)) (B₂ (A₂ .liftr (u₀ .fst)) .liftr (u₀ .snd))
         .trr (u₀ .thd))
  

  $ narya prod.ny
  prod⁽ᵉ⁾ A₂ B₂ .trr u₀
    : prod A₁ B₁
  
  A₂ .trr (u₀ .fst)
    : A₁
  
  B₂ .trr (u₀ .snd)
    : B₁
  
  prod⁽ᵉ⁾ A₂ B₂ .liftr u₀
    : prod⁽ᵉ⁾ A₂ B₂ u₀ (prod⁽ᵉ⁾ A₂ B₂ .trr u₀)
  
  A₂ .liftr (u₀ .fst)
    : A₂ (u₀ .fst) (A₂ .trr (u₀ .fst))
  
  B₂ .liftr (u₀ .snd)
    : B₂ (u₀ .snd) (B₂ .trr (u₀ .snd))
  

  $ narya m.ny
  M⁽ᵉ⁾ A₂ B₂ .trr u₀
    : M A₁ B₁
  
  A₂ .trr (u₀ .recv)
    : A₁
  
  M⁽ᵉ⁾ A₂ B₂ .trr (u₀ .send (B₂ (A₂ .liftr (u₀ .recv)) .trl b₁))
    : M A₁ B₁
  
  M⁽ᵉ⁾ A₂ B₂ .liftr u₀
    : M⁽ᵉ⁾ A₂ B₂ u₀ (M⁽ᵉ⁾ A₂ B₂ .trr u₀)
  
  A₂ .liftr (u₀ .recv)
    : A₂ (u₀ .recv) (A₂ .trr (u₀ .recv))
  
  M⁽ᵉᵉ⁾ A₂⁽¹ᵉ⁾ B₂⁽¹ᵉ⁾
      (refl u₀
       .send
         (B₂⁽ᵉ¹⁾ (sym (Id A₂ .liftr.1 (refl u₀ .recv))) b₂
              (B₂ (A₂ .liftr (u₀ .recv)) .liftl b₁)
          .trl (refl b₁)))
      (M⁽ᵉᵉ⁾ A₂⁽¹ᵉ⁾ B₂⁽¹ᵉ⁾
       .trr.1
         (refl u₀
          .send (B₂⁽¹ᵉ⁾ (Id A₂ .liftr.1 (refl u₀ .recv)) .trl.1 (refl b₁))))
    .trl (M⁽ᵉ⁾ A₂ B₂ .liftr (u₀ .send (B₂ (A₂ .liftr (u₀ .recv)) .trl b₁)))
    : M⁽ᵉ⁾ A₂ B₂ (u₀ .send b₀)
        (M⁽ᵉ⁾ A₂ B₂ .trr (u₀ .send (B₂ (A₂ .liftr (u₀ .recv)) .trl b₁)))
  
  M⁽ᵉᵉ⁾ A₂⁽¹ᵉ⁾ B₂⁽¹ᵉ⁾
      (refl u₀
       .send
         (B₂⁽ᵉ¹⁾ (sym (Id A₂ .liftr.1 (refl u₀ .recv))) b₂
              (B₂ (A₂ .liftr (u₀ .recv)) .liftl b₁)
          .trl (refl b₁)))
      (M⁽ᵉᵉ⁾ A₂⁽¹ᵉ⁾ B₂⁽¹ᵉ⁾
       .trr.1
         (refl u₀
          .send (B₂⁽¹ᵉ⁾ (Id A₂ .liftr.1 (refl u₀ .recv)) .trl.1 (refl b₁))))
    .trl (M⁽ᵉ⁾ A₂ B₂ .liftr (u₀ .send (B₂ (A₂ .liftr (u₀ .recv)) .trl b₁)))
    : M⁽ᵉ⁾ A₂ B₂ (u₀ .send b₀)
        (M⁽ᵉ⁾ A₂ B₂ .trr (u₀ .send (B₂ (A₂ .liftr (u₀ .recv)) .trl b₁)))
  

Gel is not allowed

  $ narya -e "def Gel (A B : Type) (R : A → B → Type) : Id Type A B ≔ sig ( x .ungel : R x.0 x.1 )"
   ￫ error[E0100]
   ￭ command-line exec string
   1 | def Gel (A B : Type) (R : A → B → Type) : Id Type A B ≔ sig ( x .ungel : R x.0 x.1 )
     ^ unimplemented: general higher-dimensional types in HOTT: use glue
  
  [1]

  $ narya -v glue.ny
   ￫ info[I0000]
   ￮ constant GlueArgs defined
  
   ￫ info[I0000]
   ￮ constant glueA defined
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom R assumed
  
   ￫ info[I0001]
   ￮ axiom Rb assumed
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0000]
   ￮ constant glue.trr defined
  
   ￫ info[I0000]
   ￮ constant glue.liftr defined
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0000]
   ￮ constant glue.trl defined
  
   ￫ info[I0000]
   ￮ constant glue.liftl defined
  


  $ narya glue2.ny
  glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
    (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) .trr.1
    : {𝑥₀ : A₀} {𝑥₁ : A₁} (𝑥₂ : A₂ 𝑥₀ 𝑥₁) →⁽ᵉ⁾ B₂ (Rb₀ .trr 𝑥₀) (Rb₁ .trr 𝑥₁)
  
  glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
    (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) .trl.1
    : {𝑥₀ : B₀} {𝑥₁ : B₁} (𝑥₂ : B₂ 𝑥₀ 𝑥₁) →⁽ᵉ⁾ A₂ (Rb₀ .trl 𝑥₀) (Rb₁ .trl 𝑥₁)
  
  glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
    (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) .liftr.1
    : {x₀₀ : A₀} {x₀₁ : A₁} (x₀₂ : A₂ x₀₀ x₀₁)
      →⁽ᵉ⁾ glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
             (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) x₀₂
             (Rb₂ .trr x₀₂) (_ ≔ Rb₀ .liftr x₀₀) (_ ≔ Rb₁ .liftr x₀₁)
  
  glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
    (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) .liftl.1
    : {x₁₀ : B₀} {x₁₁ : B₁} (x₁₂ : B₂ x₁₀ x₁₁)
      →⁽ᵉ⁾ glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
             (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) (Rb₂ .trl x₁₂)
             x₁₂ (_ ≔ Rb₀ .liftl x₁₀) (_ ≔ Rb₁ .liftl x₁₁)
  
  sym
    (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
       (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) .trr.1
    : {𝑥₀ : A₀} {𝑥₁ : B₀}
      (𝑥₂
      : glue A₀ B₀ R₀ (Rb₀ .trr) (Rb₀ .liftr) (Rb₀ .utrr) (Rb₀ .uliftr)
          (Rb₀ .trl) (Rb₀ .liftl) (Rb₀ .utrl) (Rb₀ .uliftl) 𝑥₀ 𝑥₁)
      →⁽ᵉ⁾ glue A₁ B₁ R₁ (Rb₁ .trr) (Rb₁ .liftr) (Rb₁ .utrr) (Rb₁ .uliftr)
             (Rb₁ .trl) (Rb₁ .liftl) (Rb₁ .utrl) (Rb₁ .uliftl) (A₂ .trr 𝑥₀)
             (B₂ .trr 𝑥₁)
  
  sym
    (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
       (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) .trl.1
    : {𝑥₀ : A₁} {𝑥₁ : B₁}
      (𝑥₂
      : glue A₁ B₁ R₁ (Rb₁ .trr) (Rb₁ .liftr) (Rb₁ .utrr) (Rb₁ .uliftr)
          (Rb₁ .trl) (Rb₁ .liftl) (Rb₁ .utrl) (Rb₁ .uliftl) 𝑥₀ 𝑥₁)
      →⁽ᵉ⁾ glue A₀ B₀ R₀ (Rb₀ .trr) (Rb₀ .liftr) (Rb₀ .utrr) (Rb₀ .uliftr)
             (Rb₀ .trl) (Rb₀ .liftl) (Rb₀ .utrl) (Rb₀ .uliftl) (A₂ .trl 𝑥₀)
             (B₂ .trl 𝑥₁)
  
  sym
    (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
       (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) .liftr.1
    : {x₀₀ : A₀} {x₀₁ : B₀}
      (x₀₂
      : glue A₀ B₀ R₀ (Rb₀ .trr) (Rb₀ .liftr) (Rb₀ .utrr) (Rb₀ .uliftr)
          (Rb₀ .trl) (Rb₀ .liftl) (Rb₀ .utrl) (Rb₀ .uliftl) x₀₀ x₀₁)
      →⁽ᵉ⁾ sym
             (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr)
                (Rb₂ .uliftr) (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl)
                (Rb₂ .uliftl)) x₀₂ {A₂ .trr x₀₀} {B₂ .trr x₀₁}
             (_ ≔ R₂ (A₂ .liftr x₀₀) (B₂ .liftr x₀₁) .trr (x₀₂ .unglue))
             (A₂ .liftr x₀₀) (B₂ .liftr x₀₁)
  
  sym
    (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
       (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) .liftl.1
    : {x₁₀ : A₁} {x₁₁ : B₁}
      (x₁₂
      : glue A₁ B₁ R₁ (Rb₁ .trr) (Rb₁ .liftr) (Rb₁ .utrr) (Rb₁ .uliftr)
          (Rb₁ .trl) (Rb₁ .liftl) (Rb₁ .utrl) (Rb₁ .uliftl) x₁₀ x₁₁)
      →⁽ᵉ⁾ sym
             (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr)
                (Rb₂ .uliftr) (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl)
                (Rb₂ .uliftl)) {A₂ .trl x₁₀} {B₂ .trl x₁₁}
             (_ ≔ R₂ (A₂ .liftl x₁₀) (B₂ .liftl x₁₁) .trl (x₁₂ .unglue)) x₁₂
             (A₂ .liftl x₁₀) (B₂ .liftl x₁₁)
  
  glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
    (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) a₂ b₂ .trr
    : glue A₀ B₀ R₀ (Rb₀ .trr) (Rb₀ .liftr) (Rb₀ .utrr) (Rb₀ .uliftr)
        (Rb₀ .trl) (Rb₀ .liftl) (Rb₀ .utrl) (Rb₀ .uliftl) a₀ b₀
      → glue A₁ B₁ R₁ (Rb₁ .trr) (Rb₁ .liftr) (Rb₁ .utrr) (Rb₁ .uliftr)
          (Rb₁ .trl) (Rb₁ .liftl) (Rb₁ .utrl) (Rb₁ .uliftl) a₁ b₁
  
  glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
    (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) a₂ b₂ .trl
    : glue A₁ B₁ R₁ (Rb₁ .trr) (Rb₁ .liftr) (Rb₁ .utrr) (Rb₁ .uliftr)
        (Rb₁ .trl) (Rb₁ .liftl) (Rb₁ .utrl) (Rb₁ .uliftl) a₁ b₁
      → glue A₀ B₀ R₀ (Rb₀ .trr) (Rb₀ .liftr) (Rb₀ .utrr) (Rb₀ .uliftr)
          (Rb₀ .trl) (Rb₀ .liftl) (Rb₀ .utrl) (Rb₀ .uliftl) a₀ b₀
  
  glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
    (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) a₂ b₂ .liftr
    : (x₀
      : glue A₀ B₀ R₀ (Rb₀ .trr) (Rb₀ .liftr) (Rb₀ .utrr) (Rb₀ .uliftr)
          (Rb₀ .trl) (Rb₀ .liftl) (Rb₀ .utrl) (Rb₀ .uliftl) a₀ b₀)
      → glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
          (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) a₂ b₂ x₀
          (_ ≔ R₂ a₂ b₂ .trr (x₀ .unglue))
  
  glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
    (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) a₂ b₂ .liftl
    : (x₁
      : glue A₁ B₁ R₁ (Rb₁ .trr) (Rb₁ .liftr) (Rb₁ .utrr) (Rb₁ .uliftr)
          (Rb₁ .trl) (Rb₁ .liftl) (Rb₁ .utrl) (Rb₁ .uliftl) a₁ b₁)
      → glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
          (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl) a₂ b₂
          (_ ≔ R₂ a₂ b₂ .trl (x₁ .unglue)) x₁
  
  sym
    (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
       (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) g₀ g₁ .trr
    : A₂ a₀ a₁ → B₂ b₀ b₁
  
  sym
    (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
       (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) g₀ g₁ .trl
    : B₂ b₀ b₁ → A₂ a₀ a₁
  
  sym
    (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
       (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) g₀ g₁ .liftr
    : (x₀ : A₂ a₀ a₁)
      → sym
          (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
             (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) g₀ g₁ x₀
          (Id B₂ (Rb₀ .utrr a₀ b₀ r₀) (Rb₁ .utrr a₁ b₁ r₁) .trl (Rb₂ .trr x₀))
  
  sym
    (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
       (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) g₀ g₁ .liftl
    : (x₁ : B₂ b₀ b₁)
      → sym
          (glue⁽ᵉ⁾ A₂ B₂ R₂ (Rb₂ .trr) (Rb₂ .liftr) (Rb₂ .utrr) (Rb₂ .uliftr)
             (Rb₂ .trl) (Rb₂ .liftl) (Rb₂ .utrl) (Rb₂ .uliftl)) g₀ g₁
          (Id A₂ (Rb₀ .utrl a₀ b₀ r₀) (Rb₁ .utrl a₁ b₁ r₁) .trl (Rb₂ .trl x₁))
          x₁
  

  $ narya flip.ny
  f.
    : 𝔹
  
  t.
    : 𝔹
  
  (_ ≔ ())
    : glue 𝔹 𝔹 flips (a ↦ flips11 .contrr a .center .fst)
        (a ↦ flips11 .contrr a .center .snd)
        (a b r ↦ flips11 .contrr a .contract (b, r) .fst)
        (a b r ↦ flips11 .contrr a .contract (b, r) .snd)
        (b ↦ flips11 .contrl b .center .fst)
        (b ↦ flips11 .contrl b .center .snd)
        (a b r ↦ flips11 .contrl b .contract (a, r) .fst)
        (a b r ↦ flips11 .contrl b .contract (a, r) .snd) t. f.
  
  (_ ≔ ())
    : glue 𝔹 𝔹 flips (a ↦ flips11 .contrr a .center .fst)
        (a ↦ flips11 .contrr a .center .snd)
        (a b r ↦ flips11 .contrr a .contract (b, r) .fst)
        (a b r ↦ flips11 .contrr a .contract (b, r) .snd)
        (b ↦ flips11 .contrl b .center .fst)
        (b ↦ flips11 .contrl b .center .snd)
        (a b r ↦ flips11 .contrl b .contract (a, r) .fst)
        (a b r ↦ flips11 .contrl b .contract (a, r) .snd) f. t.
  
  $ narya pi3.ny
  B222
      (A222 (A022 (A002 .liftl a001) (A012 .liftl a011) .liftl a021)
           (A122 (A102 .liftl a101) (A112 .liftl a111) .liftl a121)
           (A202 (A002 .liftl a001) (A102 .liftl a101) .liftl a201)
           (A212 (A012 .liftl a011) (A112 .liftl a111) .liftl a211)
       .liftl a221)
      (f022 (A022 (A002 .liftl a001) (A012 .liftl a011) .liftl a021))
      (f122 (A122 (A102 .liftl a101) (A112 .liftl a111) .liftl a121))
      (f202 (A202 (A002 .liftl a001) (A102 .liftl a101) .liftl a201))
      (f212 (A212 (A012 .liftl a011) (A112 .liftl a111) .liftl a211))
    .trr
      (f220
         (A222 (A022 (A002 .liftl a001) (A012 .liftl a011) .liftl a021)
              (A122 (A102 .liftl a101) (A112 .liftl a111) .liftl a121)
              (A202 (A002 .liftl a001) (A102 .liftl a101) .liftl a201)
              (A212 (A012 .liftl a011) (A112 .liftl a111) .liftl a211)
          .trl a221))
    : B221 a221 (f021 a021) (f121 a121) (f201 a201) (f211 a211)
  
  B222
      (A222 (A022 (A002 .liftr a000) (A012 .liftr a010) .liftr a020)
           (A122 (A102 .liftr a100) (A112 .liftr a110) .liftr a120)
           (A202 (A002 .liftr a000) (A102 .liftr a100) .liftr a200)
           (A212 (A012 .liftr a010) (A112 .liftr a110) .liftr a210)
       .liftr a220)
      (f022 (A022 (A002 .liftr a000) (A012 .liftr a010) .liftr a020))
      (f122 (A122 (A102 .liftr a100) (A112 .liftr a110) .liftr a120))
      (f202 (A202 (A002 .liftr a000) (A102 .liftr a100) .liftr a200))
      (f212 (A212 (A012 .liftr a010) (A112 .liftr a110) .liftr a210))
    .trl
      (f221
         (A222 (A022 (A002 .liftr a000) (A012 .liftr a010) .liftr a020)
              (A122 (A102 .liftr a100) (A112 .liftr a110) .liftr a120)
              (A202 (A002 .liftr a000) (A102 .liftr a100) .liftr a200)
              (A212 (A012 .liftr a010) (A112 .liftr a110) .liftr a210)
          .trr a220))
    : B220 a220 (f020 a020) (f120 a120) (f200 a200) (f210 a210)
  
