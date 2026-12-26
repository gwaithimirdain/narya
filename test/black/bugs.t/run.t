  $ narya -v issue69.ny
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom C assumed
  
   ￫ info[I0000]
   ￮ constant D defined
  
   ￫ info[I0000]
   ￮ constant get_a defined
  
   ￫ info[I0000]
   ￮ constant get_f defined
  

  $ narya -display-size ∞ issue84.ny
  (Id A ⇒ Id B) .trr
    : (A → B) → A → B
  
  a1 ↦ Id B .trr (f (Id A .trl a1))
    : A → B
  
  (Id A ⇒ Id B) .liftr
    : (x₀ : A → B)
      → {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁)
        →⁽ᵉ⁾ Id B (x₀ 𝑥₀) (Id B .trr (x₀ (Id A .trl 𝑥₁)))
  
  a ⤇
  B⁽ᵉᵉ⁾ (ap f (A⁽ᵉᵉ⁾ a.2 (Id A .liftl a.1) .trl (refl a.1)))
      (B⁽ᵉᵉ⁾ .trr.1 (ap f (A⁽ᵉᵉ⁾ .trl.1 (refl a.1))))
  .trl (Id B .liftr (f (Id A .trl a.1)))
    : {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁)
      →⁽ᵉ⁾ Id B (f 𝑥₀) (Id B .trr (f (Id A .trl 𝑥₁)))
  
  (Id A ⇒ Id B) .trl
    : (A → B) → A → B
  
  a0 ↦ Id B .trl (f (Id A .trr a0))
    : A → B
  
  (Id A ⇒ Id B) .liftl
    : (x₁ : A → B)
      → {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁)
        →⁽ᵉ⁾ Id B (Id B .trl (x₁ (Id A .trr 𝑥₀))) (x₁ 𝑥₁)
  
  a ⤇
  B⁽ᵉᵉ⁾ (B⁽ᵉᵉ⁾ .trl.1 (ap f (A⁽ᵉᵉ⁾ .trr.1 (refl a.0))))
      (ap f (A⁽ᵉᵉ⁾ a.2 (Id A .liftr a.0) .trr (refl a.0)))
  .trl (Id B .liftl (f (Id A .trr a.0)))
    : {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁)
      →⁽ᵉ⁾ Id B (Id B .trl (f (Id A .trr 𝑥₀))) (f 𝑥₁)
  
  (A⁽ᵉᵉ⁾ ⇒ B⁽ᵉᵉ⁾) (ap f) (ap f) .trr
    : ({𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁) →⁽ᵉ⁾ Id B (f 𝑥₀) (f 𝑥₁))
      → {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁) →⁽ᵉ⁾ Id B (f 𝑥₀) (f 𝑥₁)
  
  a ⤇
  B⁽ᵉᵉ⁾ (ap f (Id A .liftl a.0)) (ap f (Id A .liftl a.1))
  .trr (ap f (A⁽ᵉᵉ⁾ (Id A .liftl a.0) (Id A .liftl a.1) .trl a.2))
    : {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁) →⁽ᵉ⁾ Id B (f 𝑥₀) (f 𝑥₁)
  
  (A⁽ᵉᵉ⁾ ⇒ B⁽ᵉᵉ⁾) (ap f) (ap f) .liftr
    : (x₀ : {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁) →⁽ᵉ⁾ Id B (f 𝑥₀) (f 𝑥₁))
      → {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
        {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
        (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
        →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (x₀ 𝑥₂₀)
                (B⁽ᵉᵉ⁾ (ap f (Id A .liftl 𝑥₀₁)) (ap f (Id A .liftl 𝑥₁₁))
                 .trr
                   (x₀ (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₀₁) (Id A .liftl 𝑥₁₁) .trl 𝑥₂₁)))
  
  a ⤇
  B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ a.02 (Id A .liftl a.01) .liftl (refl a.01))))
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11) .liftr a.12))
      (f⁽ᵉᵉ⁾
         (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ a.02 (Id A .liftl a.01) .trl (refl a.01))
              (Id A .liftr a.10)
          .liftr a.20))
      (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01)))
           (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (Id A .liftr a.11)))
       .trr.1
         (f⁽ᵉᵉ⁾
            (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01))
                 (A⁽ᵉᵉ⁾ .liftl.1 (Id A .liftr a.11))
             .trl.1 (A⁽ᵉᵉ⁾ (refl a.01) (Id A .liftr a.11) .liftr a.21))))
  .trl
    (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01)))
         (f⁽ᵉᵉ⁾
            (sym
               (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11) .trr a.12)
                    (Id A .liftl (Id A .trr a.11))
                .liftl (A⁽ᵉᵉ⁾ .trr.1 (refl a.11)))))
         (f⁽ᵉᵉ⁾
            (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .trl.1 (refl a.01))
                 (A⁽ᵉᵉ⁾
                      (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11) .trr a.12)
                      (Id A .liftl (Id A .trr a.11))
                  .trl (A⁽ᵉᵉ⁾ .trr.1 (refl a.11)))
             .liftr
               (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ a.02 (Id A .liftl a.01) .trl (refl a.01))
                    (Id A .liftr a.10)
                .trr a.20)))
         (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01)))
              (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.11))))
          .trr.1
            (f⁽ᵉᵉ⁾
               (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01))
                    (A⁽ᵉᵉ⁾ .liftl.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.11)))
                .trl.1
                  (A⁽ᵉᵉ⁾ (refl a.01) (A⁽ᵉᵉ⁾ .trr.1 (refl a.11))
                   .liftr (A⁽ᵉᵉ⁾ (refl a.01) (Id A .liftr a.11) .trr a.21)))))
     .trl
       (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01)))
            (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.11))))
            (f⁽ᵉᵉ⁾
               (A⁽ᵉᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01)))
                    (sym (A⁽ᵉᵉ⁾ .liftl.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.11))))
                    (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01))
                         (sym
                            (A⁽ᵉᵉ⁾
                                 (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11)
                                  .trr a.12) (Id A .liftl (Id A .trr a.11))
                             .liftl (A⁽ᵉᵉ⁾ .trr.1 (refl a.11))))
                         (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .trl.1 (refl a.01))
                              (A⁽ᵉᵉ⁾
                                   (A⁽ᵉᵉ⁾ (Id A .liftr a.10)
                                        (Id A .liftr a.11)
                                    .trr a.12) (Id A .liftl (Id A .trr a.11))
                               .trl (A⁽ᵉᵉ⁾ .trr.1 (refl a.11)))
                          .liftr
                            (A⁽ᵉᵉ⁾
                                 (A⁽ᵉᵉ⁾ a.02 (Id A .liftl a.01)
                                  .trl (refl a.01)) (Id A .liftr a.10)
                             .trr a.20))
                         (A⁽ᵉᵉ⁾ (refl a.01) (A⁽ᵉᵉ⁾ .trr.1 (refl a.11))
                          .liftr
                            (A⁽ᵉᵉ⁾ (refl a.01) (Id A .liftr a.11) .trr a.21))
                     .trr
                       (A⁽ᵉᵉᵉ⁾
                            (sym
                               (A⁽ᵉᵉ⁾ a.02 (Id A .liftl a.01)
                                .liftl (refl a.01)))
                            (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11)
                             .liftr a.12)
                            (A⁽ᵉᵉ⁾
                                 (A⁽ᵉᵉ⁾ a.02 (Id A .liftl a.01)
                                  .trl (refl a.01)) (Id A .liftr a.10)
                             .liftr a.20)
                            (A⁽ᵉᵉ⁾ (refl a.01) (Id A .liftr a.11) .liftr a.21)
                        .trr a.22))
                    (A⁽ᵉᵉ⁾ (Id A .liftl a.01) (Id A .liftl (Id A .trr a.11))
                     .liftl
                       (A⁽ᵉᵉ⁾ (refl a.01) (A⁽ᵉᵉ⁾ .trr.1 (refl a.11))
                        .trr (A⁽ᵉᵉ⁾ (refl a.01) (Id A .liftr a.11) .trr a.21)))
                .trl
                  (A⁽ᵉᵉᵉ⁾ a.01⁽ᵉᵉ⁾ (A⁽ᵉᵉᵉ⁾ .trr.1 a.11⁽ᵉᵉ⁾)
                   .trr.1
                     (A⁽ᵉᵉᵉ⁾ a.01⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.11))
                      .trr.1 (refl a.21)))))
            (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01)))
                 (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.11))))
             .trr.1
               (f⁽ᵉᵉ⁾
                  (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftl.1 (refl a.01))
                       (A⁽ᵉᵉ⁾ .liftl.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.11)))
                   .trl.1
                     (A⁽ᵉᵉᵉ⁾ a.01⁽ᵉᵉ⁾ (A⁽ᵉᵉᵉ⁾ .trr.1 a.11⁽ᵉᵉ⁾)
                      .trr.1
                        (A⁽ᵉᵉᵉ⁾ a.01⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.11))
                         .trr.1 (refl a.21))))))
        .trl
          (B⁽ᵉᵉ⁾ (ap f (Id A .liftl a.01))
               (ap f (Id A .liftl (Id A .trr a.11)))
           .liftr
             (ap f
                (A⁽ᵉᵉ⁾ (Id A .liftl a.01) (Id A .liftl (Id A .trr a.11))
                 .trl
                   (A⁽ᵉᵉ⁾ (refl a.01) (A⁽ᵉᵉ⁾ .trr.1 (refl a.11))
                    .trr (A⁽ᵉᵉ⁾ (refl a.01) (Id A .liftr a.11) .trr a.21)))))))
    : {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
      {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
      (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
      →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (ap f 𝑥₂₀)
              (B⁽ᵉᵉ⁾ (ap f (Id A .liftl 𝑥₀₁)) (ap f (Id A .liftl 𝑥₁₁))
               .trr
                 (ap f (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₀₁) (Id A .liftl 𝑥₁₁) .trl 𝑥₂₁)))
  
  (A⁽ᵉᵉ⁾ ⇒ B⁽ᵉᵉ⁾) (ap f) (ap f) .trl
    : ({𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁) →⁽ᵉ⁾ Id B (f 𝑥₀) (f 𝑥₁))
      → {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁) →⁽ᵉ⁾ Id B (f 𝑥₀) (f 𝑥₁)
  
  a ⤇
  B⁽ᵉᵉ⁾ (ap f (Id A .liftr a.0)) (ap f (Id A .liftr a.1))
  .trl (ap f (A⁽ᵉᵉ⁾ (Id A .liftr a.0) (Id A .liftr a.1) .trr a.2))
    : {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁) →⁽ᵉ⁾ Id B (f 𝑥₀) (f 𝑥₁)
  
  (A⁽ᵉᵉ⁾ ⇒ B⁽ᵉᵉ⁾) (ap f) (ap f) .liftl
    : (x₁ : {𝑥₀ : A} {𝑥₁ : A} (𝑥₂ : Id A 𝑥₀ 𝑥₁) →⁽ᵉ⁾ Id B (f 𝑥₀) (f 𝑥₁))
      → {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
        {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
        (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
        →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂)
                (B⁽ᵉᵉ⁾ (ap f (Id A .liftr 𝑥₀₀)) (ap f (Id A .liftr 𝑥₁₀))
                 .trl
                   (x₁ (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₀₀) (Id A .liftr 𝑥₁₀) .trr 𝑥₂₀)))
                (x₁ 𝑥₂₁)
  
  a ⤇
  B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ a.02 (Id A .liftr a.00) .liftr (refl a.00))))
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11) .liftr a.12))
      (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00)))
           (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (Id A .liftr a.10)))
       .trl.1
         (f⁽ᵉᵉ⁾
            (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00))
                 (A⁽ᵉᵉ⁾ .liftr.1 (Id A .liftr a.10))
             .trr.1 (A⁽ᵉᵉ⁾ (refl a.00) (Id A .liftr a.10) .liftr a.20))))
      (f⁽ᵉᵉ⁾
         (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ a.02 (Id A .liftr a.00) .trr (refl a.00))
              (Id A .liftr a.11)
          .liftr a.21))
  .trl
    (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00)))
         (f⁽ᵉᵉ⁾
            (sym
               (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11) .trr a.12)
                    (Id A .liftr (Id A .trr a.10))
                .liftr (A⁽ᵉᵉ⁾ .trr.1 (refl a.10)))))
         (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00)))
              (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.10))))
          .trl.1
            (f⁽ᵉᵉ⁾
               (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00))
                    (A⁽ᵉᵉ⁾ .liftr.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.10)))
                .trr.1
                  (A⁽ᵉᵉ⁾ (refl a.00) (A⁽ᵉᵉ⁾ .trr.1 (refl a.10))
                   .liftr (A⁽ᵉᵉ⁾ (refl a.00) (Id A .liftr a.10) .trr a.20)))))
         (f⁽ᵉᵉ⁾
            (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .trr.1 (refl a.00))
                 (A⁽ᵉᵉ⁾
                      (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11) .trr a.12)
                      (Id A .liftr (Id A .trr a.10))
                  .trr (A⁽ᵉᵉ⁾ .trr.1 (refl a.10)))
             .liftr
               (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ a.02 (Id A .liftr a.00) .trr (refl a.00))
                    (Id A .liftr a.11)
                .trr a.21)))
     .trl
       (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00)))
            (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.10))))
            (B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00)))
                 (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.10))))
             .trl.1
               (f⁽ᵉᵉ⁾
                  (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00))
                       (A⁽ᵉᵉ⁾ .liftr.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.10)))
                   .trr.1
                     (A⁽ᵉᵉᵉ⁾ a.00⁽ᵉᵉ⁾ (A⁽ᵉᵉᵉ⁾ .trr.1 a.10⁽ᵉᵉ⁾)
                      .trr.1
                        (A⁽ᵉᵉᵉ⁾ a.00⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.10))
                         .trr.1 (refl a.20))))))
            (f⁽ᵉᵉ⁾
               (A⁽ᵉᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00)))
                    (sym (A⁽ᵉᵉ⁾ .liftr.1 (A⁽ᵉᵉ⁾ .trr.1 (refl a.10))))
                    (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.00))
                         (sym
                            (A⁽ᵉᵉ⁾
                                 (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11)
                                  .trr a.12) (Id A .liftr (Id A .trr a.10))
                             .liftr (A⁽ᵉᵉ⁾ .trr.1 (refl a.10))))
                         (A⁽ᵉᵉ⁾ (refl a.00) (A⁽ᵉᵉ⁾ .trr.1 (refl a.10))
                          .liftr
                            (A⁽ᵉᵉ⁾ (refl a.00) (Id A .liftr a.10) .trr a.20))
                         (A⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .trr.1 (refl a.00))
                              (A⁽ᵉᵉ⁾
                                   (A⁽ᵉᵉ⁾ (Id A .liftr a.10)
                                        (Id A .liftr a.11)
                                    .trr a.12) (Id A .liftr (Id A .trr a.10))
                               .trr (A⁽ᵉᵉ⁾ .trr.1 (refl a.10)))
                          .liftr
                            (A⁽ᵉᵉ⁾
                                 (A⁽ᵉᵉ⁾ a.02 (Id A .liftr a.00)
                                  .trr (refl a.00)) (Id A .liftr a.11)
                             .trr a.21))
                     .trr
                       (A⁽ᵉᵉᵉ⁾
                            (sym
                               (A⁽ᵉᵉ⁾ a.02 (Id A .liftr a.00)
                                .liftr (refl a.00)))
                            (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11)
                             .liftr a.12)
                            (A⁽ᵉᵉ⁾ (refl a.00) (Id A .liftr a.10) .liftr a.20)
                            (A⁽ᵉᵉ⁾
                                 (A⁽ᵉᵉ⁾ a.02 (Id A .liftr a.00)
                                  .trr (refl a.00)) (Id A .liftr a.11)
                             .liftr a.21)
                        .trr a.22))
                    (A⁽ᵉᵉ⁾ (Id A .liftr a.00) (Id A .liftr (Id A .trr a.10))
                     .liftr
                       (A⁽ᵉᵉ⁾ (refl a.00) (A⁽ᵉᵉ⁾ .trr.1 (refl a.10))
                        .trr (A⁽ᵉᵉ⁾ (refl a.00) (Id A .liftr a.10) .trr a.20)))
                .trr
                  (A⁽ᵉᵉᵉ⁾ a.00⁽ᵉᵉ⁾ (A⁽ᵉᵉᵉ⁾ .trr.1 a.10⁽ᵉᵉ⁾)
                   .trr.1
                     (A⁽ᵉᵉᵉ⁾ a.00⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.10))
                      .trr.1 (refl a.20)))))
        .trl
          (B⁽ᵉᵉ⁾ (ap f (Id A .liftr a.00))
               (ap f (Id A .liftr (Id A .trr a.10)))
           .liftl
             (ap f
                (A⁽ᵉᵉ⁾ (Id A .liftr a.00) (Id A .liftr (Id A .trr a.10))
                 .trr
                   (A⁽ᵉᵉ⁾ (refl a.00) (A⁽ᵉᵉ⁾ .trr.1 (refl a.10))
                    .trr (A⁽ᵉᵉ⁾ (refl a.00) (Id A .liftr a.10) .trr a.20)))))))
    : {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
      {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
      (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
      →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂)
              (B⁽ᵉᵉ⁾ (ap f (Id A .liftr 𝑥₀₀)) (ap f (Id A .liftr 𝑥₁₀))
               .trl
                 (ap f (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₀₀) (Id A .liftr 𝑥₁₀) .trr 𝑥₂₀)))
              (ap f 𝑥₂₁)
  
  (A⁽ᵉᵉᵉ⁾ ⇒ B⁽ᵉᵉᵉ⁾) f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ .trr
    : ({𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
       {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
       (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
       →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (ap f 𝑥₂₀) (ap f 𝑥₂₁))
      → {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
        {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
        (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
        →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (ap f 𝑥₂₀) (ap f 𝑥₂₁)
  
  a ⤇
  B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.01) .liftl a.02))
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.10) (Id A .liftl a.11) .liftl a.12))
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.10) .liftl a.20))
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.01) (Id A .liftl a.11) .liftl a.21))
  .trr
    (f⁽ᵉᵉ⁾
       (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.01) .liftl a.02)
            (A⁽ᵉᵉ⁾ (Id A .liftl a.10) (Id A .liftl a.11) .liftl a.12)
            (A⁽ᵉᵉ⁾ (Id A .liftl a.00) (Id A .liftl a.10) .liftl a.20)
            (A⁽ᵉᵉ⁾ (Id A .liftl a.01) (Id A .liftl a.11) .liftl a.21)
        .trl a.22))
    : {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
      {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
      (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
      →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (ap f 𝑥₂₀) (ap f 𝑥₂₁)
  
  (A⁽ᵉᵉᵉ⁾ ⇒ B⁽ᵉᵉᵉ⁾) f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ .liftr
    : (x₀
      : {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
        {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
        (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
        →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (ap f 𝑥₂₀) (ap f 𝑥₂₁))
      → {𝑥₀₀₀ : A} {𝑥₀₀₁ : A} {𝑥₀₀₂ : Id A 𝑥₀₀₀ 𝑥₀₀₁} {𝑥₀₁₀ : A} {𝑥₀₁₁ : A}
        {𝑥₀₁₂ : Id A 𝑥₀₁₀ 𝑥₀₁₁} {𝑥₀₂₀ : Id A 𝑥₀₀₀ 𝑥₀₁₀}
        {𝑥₀₂₁ : Id A 𝑥₀₀₁ 𝑥₀₁₁} {𝑥₀₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₀₂ 𝑥₀₁₂ 𝑥₀₂₀ 𝑥₀₂₁} {𝑥₁₀₀ : A}
        {𝑥₁₀₁ : A} {𝑥₁₀₂ : Id A 𝑥₁₀₀ 𝑥₁₀₁} {𝑥₁₁₀ : A} {𝑥₁₁₁ : A}
        {𝑥₁₁₂ : Id A 𝑥₁₁₀ 𝑥₁₁₁} {𝑥₁₂₀ : Id A 𝑥₁₀₀ 𝑥₁₁₀}
        {𝑥₁₂₁ : Id A 𝑥₁₀₁ 𝑥₁₁₁} {𝑥₁₂₂ : A⁽ᵉᵉ⁾ 𝑥₁₀₂ 𝑥₁₁₂ 𝑥₁₂₀ 𝑥₁₂₁}
        {𝑥₂₀₀ : Id A 𝑥₀₀₀ 𝑥₁₀₀} {𝑥₂₀₁ : Id A 𝑥₀₀₁ 𝑥₁₀₁}
        {𝑥₂₀₂ : A⁽ᵉᵉ⁾ 𝑥₀₀₂ 𝑥₁₀₂ 𝑥₂₀₀ 𝑥₂₀₁} {𝑥₂₁₀ : Id A 𝑥₀₁₀ 𝑥₁₁₀}
        {𝑥₂₁₁ : Id A 𝑥₀₁₁ 𝑥₁₁₁} {𝑥₂₁₂ : A⁽ᵉᵉ⁾ 𝑥₀₁₂ 𝑥₁₁₂ 𝑥₂₁₀ 𝑥₂₁₁}
        {𝑥₂₂₀ : A⁽ᵉᵉ⁾ 𝑥₀₂₀ 𝑥₁₂₀ 𝑥₂₀₀ 𝑥₂₁₀} {𝑥₂₂₁ : A⁽ᵉᵉ⁾ 𝑥₀₂₁ 𝑥₁₂₁ 𝑥₂₀₁ 𝑥₂₁₁}
        (𝑥₂₂₂ : A⁽ᵉᵉᵉ⁾ 𝑥₀₂₂ 𝑥₁₂₂ 𝑥₂₀₂ 𝑥₂₁₂ 𝑥₂₂₀ 𝑥₂₂₁)
        →⁽ᵉᵉᵉ⁾ B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ 𝑥₀₂₂) (f⁽ᵉᵉ⁾ 𝑥₁₂₂) (f⁽ᵉᵉ⁾ 𝑥₂₀₂) (f⁽ᵉᵉ⁾ 𝑥₂₁₂)
                 (x₀ 𝑥₂₂₀)
                 (B⁽ᵉᵉᵉ⁾
                      (f⁽ᵉᵉ⁾
                         (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₀₀₁) (Id A .liftl 𝑥₀₁₁)
                          .liftl 𝑥₀₂₁))
                      (f⁽ᵉᵉ⁾
                         (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₁₀₁) (Id A .liftl 𝑥₁₁₁)
                          .liftl 𝑥₁₂₁))
                      (f⁽ᵉᵉ⁾
                         (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₀₀₁) (Id A .liftl 𝑥₁₀₁)
                          .liftl 𝑥₂₀₁))
                      (f⁽ᵉᵉ⁾
                         (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₀₁₁) (Id A .liftl 𝑥₁₁₁)
                          .liftl 𝑥₂₁₁))
                  .trr
                    (x₀
                       (A⁽ᵉᵉᵉ⁾
                            (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₀₀₁) (Id A .liftl 𝑥₀₁₁)
                             .liftl 𝑥₀₂₁)
                            (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₁₀₁) (Id A .liftl 𝑥₁₁₁)
                             .liftl 𝑥₁₂₁)
                            (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₀₀₁) (Id A .liftl 𝑥₁₀₁)
                             .liftl 𝑥₂₀₁)
                            (A⁽ᵉᵉ⁾ (Id A .liftl 𝑥₀₁₁) (Id A .liftl 𝑥₁₁₁)
                             .liftl 𝑥₂₁₁)
                        .trl 𝑥₂₂₁)))
  
  (A⁽ᵉᵉᵉ⁾ ⇒ B⁽ᵉᵉᵉ⁾) f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ .trl
    : ({𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
       {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
       (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
       →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (ap f 𝑥₂₀) (ap f 𝑥₂₁))
      → {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
        {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
        (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
        →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (ap f 𝑥₂₀) (ap f 𝑥₂₁)
  
  a ⤇
  B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftr a.00) (Id A .liftr a.01) .liftr a.02))
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11) .liftr a.12))
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftr a.00) (Id A .liftr a.10) .liftr a.20))
      (f⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftr a.01) (Id A .liftr a.11) .liftr a.21))
  .trl
    (f⁽ᵉᵉ⁾
       (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftr a.00) (Id A .liftr a.01) .liftr a.02)
            (A⁽ᵉᵉ⁾ (Id A .liftr a.10) (Id A .liftr a.11) .liftr a.12)
            (A⁽ᵉᵉ⁾ (Id A .liftr a.00) (Id A .liftr a.10) .liftr a.20)
            (A⁽ᵉᵉ⁾ (Id A .liftr a.01) (Id A .liftr a.11) .liftr a.21)
        .trr a.22))
    : {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
      {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
      (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
      →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (ap f 𝑥₂₀) (ap f 𝑥₂₁)
  
  (A⁽ᵉᵉᵉ⁾ ⇒ B⁽ᵉᵉᵉ⁾) f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ f⁽ᵉᵉ⁾ .liftl
    : (x₁
      : {𝑥₀₀ : A} {𝑥₀₁ : A} {𝑥₀₂ : Id A 𝑥₀₀ 𝑥₀₁} {𝑥₁₀ : A} {𝑥₁₁ : A}
        {𝑥₁₂ : Id A 𝑥₁₀ 𝑥₁₁} {𝑥₂₀ : Id A 𝑥₀₀ 𝑥₁₀} {𝑥₂₁ : Id A 𝑥₀₁ 𝑥₁₁}
        (𝑥₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₂ 𝑥₁₂ 𝑥₂₀ 𝑥₂₁)
        →⁽ᵉᵉ⁾ B⁽ᵉᵉ⁾ (ap f 𝑥₀₂) (ap f 𝑥₁₂) (ap f 𝑥₂₀) (ap f 𝑥₂₁))
      → {𝑥₀₀₀ : A} {𝑥₀₀₁ : A} {𝑥₀₀₂ : Id A 𝑥₀₀₀ 𝑥₀₀₁} {𝑥₀₁₀ : A} {𝑥₀₁₁ : A}
        {𝑥₀₁₂ : Id A 𝑥₀₁₀ 𝑥₀₁₁} {𝑥₀₂₀ : Id A 𝑥₀₀₀ 𝑥₀₁₀}
        {𝑥₀₂₁ : Id A 𝑥₀₀₁ 𝑥₀₁₁} {𝑥₀₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₀₂ 𝑥₀₁₂ 𝑥₀₂₀ 𝑥₀₂₁} {𝑥₁₀₀ : A}
        {𝑥₁₀₁ : A} {𝑥₁₀₂ : Id A 𝑥₁₀₀ 𝑥₁₀₁} {𝑥₁₁₀ : A} {𝑥₁₁₁ : A}
        {𝑥₁₁₂ : Id A 𝑥₁₁₀ 𝑥₁₁₁} {𝑥₁₂₀ : Id A 𝑥₁₀₀ 𝑥₁₁₀}
        {𝑥₁₂₁ : Id A 𝑥₁₀₁ 𝑥₁₁₁} {𝑥₁₂₂ : A⁽ᵉᵉ⁾ 𝑥₁₀₂ 𝑥₁₁₂ 𝑥₁₂₀ 𝑥₁₂₁}
        {𝑥₂₀₀ : Id A 𝑥₀₀₀ 𝑥₁₀₀} {𝑥₂₀₁ : Id A 𝑥₀₀₁ 𝑥₁₀₁}
        {𝑥₂₀₂ : A⁽ᵉᵉ⁾ 𝑥₀₀₂ 𝑥₁₀₂ 𝑥₂₀₀ 𝑥₂₀₁} {𝑥₂₁₀ : Id A 𝑥₀₁₀ 𝑥₁₁₀}
        {𝑥₂₁₁ : Id A 𝑥₀₁₁ 𝑥₁₁₁} {𝑥₂₁₂ : A⁽ᵉᵉ⁾ 𝑥₀₁₂ 𝑥₁₁₂ 𝑥₂₁₀ 𝑥₂₁₁}
        {𝑥₂₂₀ : A⁽ᵉᵉ⁾ 𝑥₀₂₀ 𝑥₁₂₀ 𝑥₂₀₀ 𝑥₂₁₀} {𝑥₂₂₁ : A⁽ᵉᵉ⁾ 𝑥₀₂₁ 𝑥₁₂₁ 𝑥₂₀₁ 𝑥₂₁₁}
        (𝑥₂₂₂ : A⁽ᵉᵉᵉ⁾ 𝑥₀₂₂ 𝑥₁₂₂ 𝑥₂₀₂ 𝑥₂₁₂ 𝑥₂₂₀ 𝑥₂₂₁)
        →⁽ᵉᵉᵉ⁾ B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ 𝑥₀₂₂) (f⁽ᵉᵉ⁾ 𝑥₁₂₂) (f⁽ᵉᵉ⁾ 𝑥₂₀₂) (f⁽ᵉᵉ⁾ 𝑥₂₁₂)
                 (B⁽ᵉᵉᵉ⁾
                      (f⁽ᵉᵉ⁾
                         (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₀₀₀) (Id A .liftr 𝑥₀₁₀)
                          .liftr 𝑥₀₂₀))
                      (f⁽ᵉᵉ⁾
                         (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₁₀₀) (Id A .liftr 𝑥₁₁₀)
                          .liftr 𝑥₁₂₀))
                      (f⁽ᵉᵉ⁾
                         (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₀₀₀) (Id A .liftr 𝑥₁₀₀)
                          .liftr 𝑥₂₀₀))
                      (f⁽ᵉᵉ⁾
                         (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₀₁₀) (Id A .liftr 𝑥₁₁₀)
                          .liftr 𝑥₂₁₀))
                  .trl
                    (x₁
                       (A⁽ᵉᵉᵉ⁾
                            (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₀₀₀) (Id A .liftr 𝑥₀₁₀)
                             .liftr 𝑥₀₂₀)
                            (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₁₀₀) (Id A .liftr 𝑥₁₁₀)
                             .liftr 𝑥₁₂₀)
                            (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₀₀₀) (Id A .liftr 𝑥₁₀₀)
                             .liftr 𝑥₂₀₀)
                            (A⁽ᵉᵉ⁾ (Id A .liftr 𝑥₀₁₀) (Id A .liftr 𝑥₁₁₀)
                             .liftr 𝑥₂₁₀)
                        .trr 𝑥₂₂₀))) (x₁ 𝑥₂₂₁)
  
  a ⤇
  B⁽ᵉᵉᵉᵉ⁾
      (f⁽ᵉᵉᵉ⁾
         (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.001) .liftl a.002)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.010) (Id A .liftl a.011) .liftl a.012)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.010) .liftl a.020)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.001) (Id A .liftl a.011) .liftl a.021)
          .liftl a.022))
      (f⁽ᵉᵉᵉ⁾
         (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.100) (Id A .liftl a.101) .liftl a.102)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.110) (Id A .liftl a.111) .liftl a.112)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.100) (Id A .liftl a.110) .liftl a.120)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.101) (Id A .liftl a.111) .liftl a.121)
          .liftl a.122))
      (f⁽ᵉᵉᵉ⁾
         (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.001) .liftl a.002)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.100) (Id A .liftl a.101) .liftl a.102)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.100) .liftl a.200)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.001) (Id A .liftl a.101) .liftl a.201)
          .liftl a.202))
      (f⁽ᵉᵉᵉ⁾
         (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.010) (Id A .liftl a.011) .liftl a.012)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.110) (Id A .liftl a.111) .liftl a.112)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.010) (Id A .liftl a.110) .liftl a.210)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.011) (Id A .liftl a.111) .liftl a.211)
          .liftl a.212))
      (f⁽ᵉᵉᵉ⁾
         (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.010) .liftl a.020)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.100) (Id A .liftl a.110) .liftl a.120)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.100) .liftl a.200)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.010) (Id A .liftl a.110) .liftl a.210)
          .liftl a.220))
      (f⁽ᵉᵉᵉ⁾
         (A⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉ⁾ (Id A .liftl a.001) (Id A .liftl a.011) .liftl a.021)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.101) (Id A .liftl a.111) .liftl a.121)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.001) (Id A .liftl a.101) .liftl a.201)
              (A⁽ᵉᵉ⁾ (Id A .liftl a.011) (Id A .liftl a.111) .liftl a.211)
          .liftl a.221))
  .trr
    (f⁽ᵉᵉᵉ⁾
       (A⁽ᵉᵉᵉᵉ⁾
            (A⁽ᵉᵉᵉ⁾
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.001) .liftl a.002)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.010) (Id A .liftl a.011) .liftl a.012)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.010) .liftl a.020)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.001) (Id A .liftl a.011) .liftl a.021)
             .liftl a.022)
            (A⁽ᵉᵉᵉ⁾
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.100) (Id A .liftl a.101) .liftl a.102)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.110) (Id A .liftl a.111) .liftl a.112)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.100) (Id A .liftl a.110) .liftl a.120)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.101) (Id A .liftl a.111) .liftl a.121)
             .liftl a.122)
            (A⁽ᵉᵉᵉ⁾
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.001) .liftl a.002)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.100) (Id A .liftl a.101) .liftl a.102)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.100) .liftl a.200)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.001) (Id A .liftl a.101) .liftl a.201)
             .liftl a.202)
            (A⁽ᵉᵉᵉ⁾
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.010) (Id A .liftl a.011) .liftl a.012)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.110) (Id A .liftl a.111) .liftl a.112)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.010) (Id A .liftl a.110) .liftl a.210)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.011) (Id A .liftl a.111) .liftl a.211)
             .liftl a.212)
            (A⁽ᵉᵉᵉ⁾
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.010) .liftl a.020)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.100) (Id A .liftl a.110) .liftl a.120)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.000) (Id A .liftl a.100) .liftl a.200)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.010) (Id A .liftl a.110) .liftl a.210)
             .liftl a.220)
            (A⁽ᵉᵉᵉ⁾
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.001) (Id A .liftl a.011) .liftl a.021)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.101) (Id A .liftl a.111) .liftl a.121)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.001) (Id A .liftl a.101) .liftl a.201)
                 (A⁽ᵉᵉ⁾ (Id A .liftl a.011) (Id A .liftl a.111) .liftl a.211)
             .liftl a.221)
        .trl a.222))
    : {𝑥₀₀₀ : A} {𝑥₀₀₁ : A} {𝑥₀₀₂ : Id A 𝑥₀₀₀ 𝑥₀₀₁} {𝑥₀₁₀ : A} {𝑥₀₁₁ : A}
      {𝑥₀₁₂ : Id A 𝑥₀₁₀ 𝑥₀₁₁} {𝑥₀₂₀ : Id A 𝑥₀₀₀ 𝑥₀₁₀} {𝑥₀₂₁ : Id A 𝑥₀₀₁ 𝑥₀₁₁}
      {𝑥₀₂₂ : A⁽ᵉᵉ⁾ 𝑥₀₀₂ 𝑥₀₁₂ 𝑥₀₂₀ 𝑥₀₂₁} {𝑥₁₀₀ : A} {𝑥₁₀₁ : A}
      {𝑥₁₀₂ : Id A 𝑥₁₀₀ 𝑥₁₀₁} {𝑥₁₁₀ : A} {𝑥₁₁₁ : A} {𝑥₁₁₂ : Id A 𝑥₁₁₀ 𝑥₁₁₁}
      {𝑥₁₂₀ : Id A 𝑥₁₀₀ 𝑥₁₁₀} {𝑥₁₂₁ : Id A 𝑥₁₀₁ 𝑥₁₁₁}
      {𝑥₁₂₂ : A⁽ᵉᵉ⁾ 𝑥₁₀₂ 𝑥₁₁₂ 𝑥₁₂₀ 𝑥₁₂₁} {𝑥₂₀₀ : Id A 𝑥₀₀₀ 𝑥₁₀₀}
      {𝑥₂₀₁ : Id A 𝑥₀₀₁ 𝑥₁₀₁} {𝑥₂₀₂ : A⁽ᵉᵉ⁾ 𝑥₀₀₂ 𝑥₁₀₂ 𝑥₂₀₀ 𝑥₂₀₁}
      {𝑥₂₁₀ : Id A 𝑥₀₁₀ 𝑥₁₁₀} {𝑥₂₁₁ : Id A 𝑥₀₁₁ 𝑥₁₁₁}
      {𝑥₂₁₂ : A⁽ᵉᵉ⁾ 𝑥₀₁₂ 𝑥₁₁₂ 𝑥₂₁₀ 𝑥₂₁₁} {𝑥₂₂₀ : A⁽ᵉᵉ⁾ 𝑥₀₂₀ 𝑥₁₂₀ 𝑥₂₀₀ 𝑥₂₁₀}
      {𝑥₂₂₁ : A⁽ᵉᵉ⁾ 𝑥₀₂₁ 𝑥₁₂₁ 𝑥₂₀₁ 𝑥₂₁₁}
      (𝑥₂₂₂ : A⁽ᵉᵉᵉ⁾ 𝑥₀₂₂ 𝑥₁₂₂ 𝑥₂₀₂ 𝑥₂₁₂ 𝑥₂₂₀ 𝑥₂₂₁)
      →⁽ᵉᵉᵉ⁾ B⁽ᵉᵉᵉ⁾ (f⁽ᵉᵉ⁾ 𝑥₀₂₂) (f⁽ᵉᵉ⁾ 𝑥₁₂₂) (f⁽ᵉᵉ⁾ 𝑥₂₀₂) (f⁽ᵉᵉ⁾ 𝑥₂₁₂)
               (f⁽ᵉᵉ⁾ 𝑥₂₂₀) (f⁽ᵉᵉ⁾ 𝑥₂₂₁)
  

  $ narya -v match_in_type.ny
   ￫ info[I0000]
   ￮ constant ⊤ defined
  
   ￫ hint[H0403]
   ￭ $TESTCASE_ROOT/match_in_type.ny
   3 | def test (m : ⊤) : match m [ star. ↦ sig () ] ≔ ?
     ^ match encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0000]
   ￮ constant test defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     m : ⊤
     ----------------------------------------------------------------------
     match #(gen) m [ star. ↦ sig () ]
  
   ￫ error[E3002]
   ￮ file match_in_type.ny contains open holes
  
  [1]

This bug was in highlighting the whole degeneracy term rather than just its argument.

  $ narya -use-ansi check_refl_loc.ny 2>&1 | sed 's/\x1b/ESC/g'
   ￫ ESC[31merror[E0401]ESC[m
   ￭ $TESTCASE_ROOT/check_refl_loc.ny
   ESC[2m9 |ESC[m def idx : Id A x x := refl ESC[4;31myESC[m
     ESC[2m^ESC[m ESC[31mterm synthesized type
         B
       but is being checked against type
         A
       unequal head constants:
         B
       does not equal
         AESC[m
  
  $ narya ascvar.ny
  b
    : B
  

  $ narya -v glued-match.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant eq.trl2 defined
  
   ￫ info[I0000]
   ￮ constant iso defined
  
   ￫ info[I0000]
   ￮ constant Id_eq_rfl defined
  

A 'match' motive that disagrees with the number of indices of the constant
being defined used to produce an anomaly when checking the constructor outputs.

  $ narya data_in_match_motive.ny
   ￫ error[E1505]
   ￭ $TESTCASE_ROOT/data_in_match_motive.ny
   7 | | zero. ↦ data [ w0. : W n zero. ]
     ^ invalid output type for constructor w0: wrong number of index arguments
  
   ￫ error[E1505]
   ￭ $TESTCASE_ROOT/data_in_match_motive.ny
   8 | | suc. m ↦ data [ w1. : W n (suc. m) ]
     ^ invalid output type for constructor w1: wrong number of index arguments
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/data_in_match_motive.ny
   6 | def W (n : N) : N → Type ≔ match n return _ ↦ Type [
   7 | | zero. ↦ data [ w0. : W n zero. ]
   8 | | suc. m ↦ data [ w1. : W n (suc. m) ]
   9 | ]
     ^ term synthesized type
         Type
       but is being checked against type
         N → Type
       unequal head terms:
         Type
       does not equal
         N → Type
  
  [1]

  $ narya data_in_match_motive2.ny
   ￫ error[E1505]
   ￭ $TESTCASE_ROOT/data_in_match_motive2.ny
   6 | | zero. ↦ data [ v0. : V n ]
     ^ invalid output type for constructor v0: wrong number of index arguments
  
   ￫ error[E1505]
   ￭ $TESTCASE_ROOT/data_in_match_motive2.ny
   7 | | suc. m ↦ data [ v1. : V n ]
     ^ invalid output type for constructor v1: wrong number of index arguments
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/data_in_match_motive2.ny
   5 | def V (n : N) : Type ≔ match n return _ ↦ N → Type [
   6 | | zero. ↦ data [ v0. : V n ]
   7 | | suc. m ↦ data [ v1. : V n ]
   8 | ]
     ^ term synthesized type
         N → Type
       but is being checked against type
         Type
       unequal head terms:
         N → Type
       does not equal
         Type
  
  [1]

  $ narya issue144.ny
  A⁽ᵉᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ .trr x⁽ᵉᵉ⁾
    : A⁽ᵉᵉ⁾ (refl x) (refl x) (refl x) (refl x)
  
  A⁽ᵉᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ .liftr x⁽ᵉᵉ⁾
    : A⁽ᵉᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾
        (A⁽ᵉᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ .trr x⁽ᵉᵉ⁾)
  
  A⁽ᵉᵉᵉᵉ⁾ x⁽ᵉᵉᵉ⁾ x⁽ᵉᵉᵉ⁾ x⁽ᵉᵉᵉ⁾ x⁽ᵉᵉᵉ⁾ x⁽ᵉᵉᵉ⁾ x⁽ᵉᵉᵉ⁾ .trr x⁽ᵉᵉᵉ⁾
    : A⁽ᵉᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾
  
  B⁽ᵉᵉᵉ⁾ (A⁽ᵉᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ .liftr x⁽ᵉᵉ⁾) u⁽ᵉᵉ⁾ u⁽ᵉᵉ⁾ u⁽ᵉᵉ⁾
      u⁽ᵉᵉ⁾
    .trr u⁽ᵉᵉ⁾
    : B⁽ᵉᵉ⁾ (A⁽ᵉᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ x⁽ᵉᵉ⁾ .trr x⁽ᵉᵉ⁾) (refl u) (refl u)
        (refl u) (refl u)
  

Projecting a higher field from a neutral with a nontrivial insertion used to
compute a type whose boundary was permuted twice.

  $ narya -v permuted_field.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0000]
   ￮ constant connectable defined
  
   ￫ info[I0000]
   ￮ constant gHasConn defined
  
   ￫ info[I0000]
   ￮ constant connectable_Br defined
  
   ￫ info[I0000]
   ￮ constant connectableᵈ defined
  
   ￫ info[I0000]
   ￮ constant gHasConnᵈ defined
  
   ￫ info[I0000]
   ￮ constant connectableᵈ_Br defined
  

A head variable that is a field variable of a record type declared with
field-variable syntax used to be displayed as unprintable, since only the
field, not the record's self-variable, has a name.

  $ narya -v field_var_head.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/field_var_head.ny
   5 | cube : A⁽ᵉᵉᵉ⁾ a0⁽ᵉᵉ⁾ lconnish a0⁽ᵉᵉ⁾ lconnish a0⁽ᵉᵉ⁾ lconn
     ^ term synthesized type
         A⁽ᵉᵉ⁾ (refl a0) a2 (refl a0) a2
       but is being checked against type
         A⁽ᵉᵉ⁾ (refl a0) a2ish (refl a0) a2ish
       unequal head variables:
         a2
       does not equal
         a2ish
  
  [1]

Likewise when the other head is not a variable.

  $ narya -v field_var_head_const.ny
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom c assumed
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/field_var_head_const.ny
   3 | def T : Type := sig ( x : A, p : Id A x x, q : Id A c c, r : Id (Id A x x) p q)
     ^ term synthesized type
         Id A c c
       but is being checked against type
         Id A x x
       unequal head terms:
         c
       does not equal
         x
  
  [1]

A degenerated field variable is displayed with the degeneracy outside it.

  $ narya field_var_deg.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/field_var_deg.ny
   3 | def T : Type := sig ( x : A, q : Id (Id A x x) (refl x) (refl x), s : Id (Id A c c) (refl c) (refl c), t : Id (Id (Id A x x) (refl x) (refl x)) q s)
     ^ term synthesized type
         A⁽ᵉᵉ⁾ (refl c) (refl c) (refl c) (refl c)
       but is being checked against type
         A⁽ᵉᵉ⁾ (refl x) (refl x) (refl x) (refl x)
       unequal head terms:
         c
       does not equal
         x
  
  [1]

A degeneracy on a field variable is named according to the field's type,
just as one on an ordinary variable is named according to its type.

  $ narya field_var_deg_type.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/field_var_deg_type.ny
   2 | def T : Type := sig ( X : Type, q : Id (Id Type X X) (refl X) (refl X), s : Id (Id Type C C) (refl C) (refl C), t : Id (Id (Id Type X X) (refl X) (refl X)) q s)
     ^ term synthesized type
         Type⁽ᵉᵉ⁾ (Id C) (Id C) (Id C) (Id C)
       but is being checked against type
         Type⁽ᵉᵉ⁾ (Id X) (Id X) (Id X) (Id X)
       unequal head terms:
         C
       does not equal
         X
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/field_var_deg_type.ny
   3 | def U (X : Type) : Type := sig ( q : Id (Id Type X X) (refl X) (refl X), s : Id (Id Type C C) (refl C) (refl C), t : Id (Id (Id Type X X) (refl X) (refl X)) q s)
     ^ term synthesized type
         Type⁽ᵉᵉ⁾ (Id C) (Id C) (Id C) (Id C)
       but is being checked against type
         Type⁽ᵉᵉ⁾ (Id X) (Id X) (Id X) (Id X)
       unequal head terms:
         C
       does not equal
         X
  
  [1]

When a record type with field variables is displayed with self-variable
syntax (here because a field name clashes with a parameter), a degeneracy
on a field variable is displayed on the projection.

  $ narya -show-implicits field_var_deg_self.ny -e "about T" -e "about T'"
  X ↦
  sig (
    𝑥 .X : Type,
    𝑥 .q : Type⁽ᵉᵉᵉ⁾ {𝑥 .X} {𝑥 .X} {Id (𝑥 .X)} {𝑥 .X} {𝑥 .X} {Id (𝑥 .X)}
             {Id (𝑥 .X)} {Id (𝑥 .X)} (𝑥 .X)⁽ᵉᵉ⁾ {𝑥 .X} {𝑥 .X} {Id (𝑥 .X)}
             {𝑥 .X} {𝑥 .X} {Id (𝑥 .X)} {Id (𝑥 .X)} {Id (𝑥 .X)} (𝑥 .X)⁽ᵉᵉ⁾
             {Id (𝑥 .X)} {Id (𝑥 .X)} (𝑥 .X)⁽ᵉᵉ⁾ {Id (𝑥 .X)} {Id (𝑥 .X)}
             (𝑥 .X)⁽ᵉᵉ⁾ (𝑥 .X)⁽ᵉᵉ⁾ (𝑥 .X)⁽ᵉᵉ⁾ )
    : (X : Type) → Type
  
  sig (
    X : Type,
    q : Type⁽ᵉᵉᵉ⁾ {X} {X} {Id X} {X} {X} {Id X} {Id X} {Id X} X⁽ᵉᵉ⁾ {X} {X}
          {Id X} {X} {X} {Id X} {Id X} {Id X} X⁽ᵉᵉ⁾ {Id X} {Id X} X⁽ᵉᵉ⁾
          {Id X} {Id X} X⁽ᵉᵉ⁾ X⁽ᵉᵉ⁾ X⁽ᵉᵉ⁾ )
    : Type
  

The output type of a constructor can't be a higher-dimensional version of the
datatype; this used to produce an anomaly.

  $ narya higher_constr_output.ny
   ￫ error[E1505]
   ￭ $TESTCASE_ROOT/higher_constr_output.ny
   1 | def seg : Type ≔ data [ zero. | one. | seg. : Id seg zero. one. ]
     ^ invalid output type for constructor seg:
       datatype must be zero-dimensional
  
   ￫ error[E1505]
   ￭ $TESTCASE_ROOT/higher_constr_output.ny
   5 | | eq. (x y : trunc A) : Id (trunc A) x y ]
     ^ invalid output type for constructor eq:
       datatype must be zero-dimensional
  
   ￫ error[E1505]
   ￭ $TESTCASE_ROOT/higher_constr_output.ny
   11 | | eq. (a : A) (x y : fam a) : Id (fam a) x y ]
      ^ invalid output type for constructor eq:
        datatype must be zero-dimensional
  
  [1]

When several branches of a multiple match share a constructor, the variables in
each are displayed with the names that it gives them, not those of the first.

  $ narya -fake-interact branch_names.ny
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0001]
   ￮ axiom P assumed
  
   ￫ info[I0000]
   ￮ constant f defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     n ≔ 0 : ℕ
     𝑥 : ℕ (not in scope)
     m ≔ suc. 𝑥 : ℕ
     p : P (suc. 𝑥)
     ----------------------------------------------------------------------
     ℕ
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     m : ℕ
     m′ ≔ suc. m : ℕ (not in scope)
     p : P (suc. m)
     n : ℕ
     n′ ≔ suc. n : ℕ (not in scope)
     ----------------------------------------------------------------------
     ℕ
  
   ￫ info[I0000]
   ￮ constant g defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?2:
     
     n ≔ 0 : ℕ
     k : ℕ
     m ≔ suc. k : ℕ
     p : P (suc. k)
     ----------------------------------------------------------------------
     ℕ
  
   ￫ info[I3003]
   ￮ hole ?3:
     
     m : ℕ
     m′ ≔ suc. m : ℕ (not in scope)
     p : P (suc. m)
     𝑥 : ℕ (not in scope)
     n ≔ suc. 𝑥 : ℕ
     ----------------------------------------------------------------------
     ℕ
  
   ￫ info[I0000]
   ￮ constant h defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?4:
     
     k : ℕ
     𝑥 ≔ suc. k : ℕ (not in scope)
     𝑦 ≔ suc. (suc. k) : ℕ (not in scope)
     m ≔ suc. (suc. (suc. k)) : ℕ
     p : P (suc. (suc. (suc. k)))
     ----------------------------------------------------------------------
     ℕ
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     n ≔ 0 : ℕ
     𝑥 : ℕ (not in scope)
     m ≔ suc. 𝑥 : ℕ
     p : P (suc. 𝑥)
     ----------------------------------------------------------------------
     ℕ
  
  p
    : P (suc. 𝑥)
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     m : ℕ
     m′ ≔ suc. m : ℕ (not in scope)
     p : P (suc. m)
     n : ℕ
     n′ ≔ suc. n : ℕ (not in scope)
     ----------------------------------------------------------------------
     ℕ
  
  m
    : ℕ
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     m : ℕ
     m′ ≔ suc. m : ℕ (not in scope)
     p : P (suc. m)
     n : ℕ
     n′ ≔ suc. n : ℕ (not in scope)
     ----------------------------------------------------------------------
     ℕ
  
  p
    : P (suc. m)
  
   ￫ info[I3003]
   ￮ hole ?2:
     
     n ≔ 0 : ℕ
     k : ℕ
     m ≔ suc. k : ℕ
     p : P (suc. k)
     ----------------------------------------------------------------------
     ℕ
  
  k
    : ℕ
  
   ￫ info[I3003]
   ￮ hole ?3:
     
     m : ℕ
     m′ ≔ suc. m : ℕ (not in scope)
     p : P (suc. m)
     𝑥 : ℕ (not in scope)
     n ≔ suc. 𝑥 : ℕ
     ----------------------------------------------------------------------
     ℕ
  
  m
    : ℕ
  
   ￫ info[I3003]
   ￮ hole ?3:
     
     m : ℕ
     m′ ≔ suc. m : ℕ (not in scope)
     p : P (suc. m)
     𝑥 : ℕ (not in scope)
     n ≔ suc. 𝑥 : ℕ
     ----------------------------------------------------------------------
     ℕ
  
  p
    : P (suc. m)
  
   ￫ info[I3003]
   ￮ hole ?4:
     
     k : ℕ
     𝑥 ≔ suc. k : ℕ (not in scope)
     𝑦 ≔ suc. (suc. k) : ℕ (not in scope)
     m ≔ suc. (suc. (suc. k)) : ℕ
     p : P (suc. (suc. (suc. k)))
     ----------------------------------------------------------------------
     ℕ
  
  p
    : P (suc. (suc. (suc. k)))
  

  $ narya branch_names_error.ny
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/branch_names_error.ny
   7 | | suc. k, zero. ↦ p
     ^ term synthesized type
         P (suc. k)
       but is being checked against type
         ℕ
       unequal head constants:
         P
       does not equal
         ℕ
  
   ￫ error[E0401]
   ￭ $TESTCASE_ROOT/branch_names_error.ny
   8 | | suc. m, suc. n ↦ p]
     ^ term synthesized type
         P (suc. m)
       but is being checked against type
         ℕ
       unequal head constants:
         P
       does not equal
         ℕ
  
  [1]
