option parametric p (rel, Br) ≔ 3
and modal ≔ spatial

{` Ternary parametricity `}

def Π : (X :♭| Type) → ((x :♭| X) → Type) → Type ≔ X Y ↦ (x :♭| X) → Y x

{` Transport and lifting `}

def trr (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f0 : (x :♭| A0) → B0 x)
  : (x :♭| A1) → B1 x
  ≔ a1 ↦ B2 (A2 .liftl a1) .trr (f0 (A2 .trl a1))

def trr_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f0 : (x :♭| A0) → B0 x)
  : Id ((x :♭| A1) → B1 x) (refl Π A2 B2 .trr f0)
      (trr A0 A1 A2 B0 B1 B2 f0)
  ≔ refl (trr A0 A1 A2 B0 B1 B2 f0)

def trl (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f1 : (x :♭| A1) → B1 x)
  : (x :♭| A0) → B0 x
  ≔ a0 ↦ B2 (A2 .liftr a0) .trl (f1 (A2 .trr a0))

def trl_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f1 : (x :♭| A1) → B1 x)
  : Id ((x :♭| A0) → B0 x) (refl Π A2 B2 .trl f1)
      (trl A0 A1 A2 B0 B1 B2 f1)
  ≔ refl (trl A0 A1 A2 B0 B1 B2 f1)

def liftr (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f0 : (x :♭| A0) → B0 x)
  : refl Π A2 B2 f0 (trr A0 A1 A2 B0 B1 B2 f0)
  ≔ a ⤇
    refl B2 (sym (sym (refl A2) a.2 (A2 .liftl a.1) .liftl (refl a.1)))
        (refl f0 (A2⁽ᵉ¹⁾ a.2 (A2 .liftl a.1) .trl (refl a.1)))
        (refl (B2 (A2 .liftl a.1) .trr (f0 (A2 .trl a.1))))
    .trl (B2 (A2 .liftl a.1) .liftr (f0 (A2 .trl a.1)))

def liftr_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f0 : (x :♭| A0) → B0 x)
  : Id (refl Π A2 B2 f0 (trr A0 A1 A2 B0 B1 B2 f0))
      (refl Π A2 B2 .liftr f0) (liftr A0 A1 A2 B0 B1 B2 f0)
  ≔ refl (liftr A0 A1 A2 B0 B1 B2 f0)

def liftl (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f1 : (x :♭| A1) → B1 x)
  : refl Π A2 B2 (trl A0 A1 A2 B0 B1 B2 f1) f1
  ≔ a ⤇
    refl B2 (sym (sym (refl A2) a.2 (A2 .liftr a.0) .liftr (refl a.0)))
        (refl (B2 (A2 .liftr a.0) .trl (f1 (A2 .trr a.0))))
        (refl f1 (A2⁽ᵉ¹⁾ a.2 (A2 .liftr a.0) .trr (refl a.0)))
    .trl (B2 (A2 .liftr a.0) .liftl (f1 (A2 .trr a.0)))

def liftl_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f1 : (x :♭| A1) → B1 x)
  : Id (refl Π A2 B2 (trl A0 A1 A2 B0 B1 B2 f1) f1)
      (refl Π A2 B2 .liftl f1) (liftl A0 A1 A2 B0 B1 B2 f1)
  ≔ refl (liftl A0 A1 A2 B0 B1 B2 f1)

{` Identity types `}

def idΠ (A :♭| Type) (B : (x :♭| A) → Type) (f0 : (x :♭| A) → B x)
  (f1 : (x :♭| A) → B x)
  : Type
  ≔ Id (Π A B) f0 f1

def idcurry (A :♭| Type) (B : (x :♭| A) → Type) (f0 : (x :♭| A) → B x)
  (f1 : (x :♭| A) → B x)
  : Type
  ≔ (a0 :♭| A) (a1 :♭| A) (a2 :♭| Id A a0 a1) → refl B a2 (f0 a0) (f1 a1)

def idto (A :♭| Type) (B : (x :♭| A) → Type) (f0 : (x :♭| A) → B x)
  (f1 : (x :♭| A) → B x) (f : idcurry A B f0 f1)
  : idΠ A B f0 f1
  ≔ a ⤇ f a.0 a.1 a.2

def idfro (A :♭| Type) (B : (x :♭| A) → Type) (f0 : (x :♭| A) → B x)
  (f1 : (x :♭| A) → B x) (g : idΠ A B f0 f1)
  : idcurry A B f0 f1
  ≔ a0 a1 a2 ↦ g a2

def idtrr (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (g : idΠ A0 B0 f00 f10)
  : idΠ A1 B1 f01 f11
  ≔ idto A1 B1 f01 f11
      (refl idcurry A2 B2 f02 f12 .trr (idfro A0 B0 f00 f10 g))

def idtrr_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (g : idΠ A0 B0 f00 f10)
  : Id (idΠ A1 B1 f01 f11) (refl idΠ A2 B2 f02 f12 .trr g)
      (idtrr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g)
  ≔ refl (idtrr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g)

def idliftr (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (g : idΠ A0 B0 f00 f10)
  : refl idΠ A2 B2 f02 f12 g
      (idtrr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g)
  ≔ refl idto A2 B2 f02 f12
      (refl idcurry A2 B2 f02 f12 .liftr (idfro A0 B0 f00 f10 g))

def idliftr_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (g : idΠ A0 B0 f00 f10)
  : Id
      (refl idΠ A2 B2 f02 f12 g
         (idtrr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g))
      (refl idΠ A2 B2 f02 f12 .liftr g)
      (idliftr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g)
  ≔ refl (idliftr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g)

def idtrl (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (g : idΠ A1 B1 f01 f11)
  : idΠ A0 B0 f00 f10
  ≔ idto A0 B0 f00 f10
      (refl idcurry A2 B2 f02 f12 .trl (idfro A1 B1 f01 f11 g))

def idtrl_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (g : idΠ A1 B1 f01 f11)
  : Id (idΠ A0 B0 f00 f10) (refl idΠ A2 B2 f02 f12 .trl g)
      (idtrl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g)
  ≔ refl (idtrl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g)

def idliftl (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (g : idΠ A1 B1 f01 f11)
  : refl idΠ A2 B2 f02 f12
      (idtrl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g) g
  ≔ refl idto A2 B2 f02 f12
      (refl idcurry A2 B2 f02 f12 .liftl (idfro A1 B1 f01 f11 g))

def idliftl_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (g : idΠ A1 B1 f01 f11)
  : Id
      (refl idΠ A2 B2 f02 f12
         (idtrl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g) g)
      (refl idΠ A2 B2 f02 f12 .liftl g)
      (idliftl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g)
  ≔ refl (idliftl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 g)

{` Bridge types `}

def brΠ (A :♭| Type) (B : (x :♭| A) → Type) (f0 : (x :♭| A) → B x)
  (f1 : (x :♭| A) → B x) (f2 : (x :♭| A) → B x)
  : Type
  ≔ Br (Π A B) f0 f1 f2

def brcurry (A :♭| Type) (B : (x :♭| A) → Type) (f0 : (x :♭| A) → B x)
  (f1 : (x :♭| A) → B x) (f2 : (x :♭| A) → B x)
  : Type
  ≔ (a0 :♭| A) (a1 :♭| A) (a2 :♭| A) (a3 :♭| Br A a0 a1 a2)
    → rel B a3 (f0 a0) (f1 a1) (f2 a2)

def brto (A :♭| Type) (B : (x :♭| A) → Type) (f0 : (x :♭| A) → B x)
  (f1 : (x :♭| A) → B x) (f2 : (x :♭| A) → B x) (f : brcurry A B f0 f1 f2)
  : brΠ A B f0 f1 f2
  ≔ a ⤇ f a.0 a.1 a.2 a.3

def brfro (A :♭| Type) (B : (x :♭| A) → Type) (f0 : (x :♭| A) → B x)
  (f1 : (x :♭| A) → B x) (f2 : (x :♭| A) → B x) (g : brΠ A B f0 f1 f2)
  : brcurry A B f0 f1 f2
  ≔ a0 a1 a2 a3 ↦ g a3

def brtrr (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (f20 : (x :♭| A0) → B0 x) (f21 : (x :♭| A1) → B1 x)
  (f22 : refl Π A2 B2 f20 f21) (g : brΠ A0 B0 f00 f10 f20)
  : brΠ A1 B1 f01 f11 f21
  ≔ brto A1 B1 f01 f11 f21
      (refl brcurry A2 B2 f02 f12 f22 .trr (brfro A0 B0 f00 f10 f20 g))

def brtrr_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (f20 : (x :♭| A0) → B0 x) (f21 : (x :♭| A1) → B1 x)
  (f22 : refl Π A2 B2 f20 f21) (g : brΠ A0 B0 f00 f10 f20)
  : Id (brΠ A1 B1 f01 f11 f21) (refl brΠ A2 B2 f02 f12 f22 .trr g)
      (brtrr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g)
  ≔ refl (brtrr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g)

def brliftr (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (f20 : (x :♭| A0) → B0 x) (f21 : (x :♭| A1) → B1 x)
  (f22 : refl Π A2 B2 f20 f21) (g : brΠ A0 B0 f00 f10 f20)
  : refl brΠ A2 B2 f02 f12 f22 g
      (brtrr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g)
  ≔ refl brto A2 B2 f02 f12 f22
      (refl brcurry A2 B2 f02 f12 f22 .liftr (brfro A0 B0 f00 f10 f20 g))

def brliftr_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (f20 : (x :♭| A0) → B0 x) (f21 : (x :♭| A1) → B1 x)
  (f22 : refl Π A2 B2 f20 f21) (g : brΠ A0 B0 f00 f10 f20)
  : Id
      (refl brΠ A2 B2 f02 f12 f22 g
         (brtrr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g))
      (refl brΠ A2 B2 f02 f12 f22 .liftr g)
      (brliftr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g)
  ≔ refl (brliftr A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g)

def brtrl (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1) (B0 : (x :♭| A0) → Type)
  (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (f20 : (x :♭| A0) → B0 x) (f21 : (x :♭| A1) → B1 x)
  (f22 : refl Π A2 B2 f20 f21) (g : brΠ A1 B1 f01 f11 f21)
  : brΠ A0 B0 f00 f10 f20
  ≔ brto A0 B0 f00 f10 f20
      (refl brcurry A2 B2 f02 f12 f22 .trl (brfro A1 B1 f01 f11 f21 g))

def brtrl_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (f20 : (x :♭| A0) → B0 x) (f21 : (x :♭| A1) → B1 x)
  (f22 : refl Π A2 B2 f20 f21) (g : brΠ A1 B1 f01 f11 f21)
  : Id (brΠ A0 B0 f00 f10 f20) (refl brΠ A2 B2 f02 f12 f22 .trl g)
      (brtrl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g)
  ≔ refl (brtrl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g)

def brliftl (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (f20 : (x :♭| A0) → B0 x) (f21 : (x :♭| A1) → B1 x)
  (f22 : refl Π A2 B2 f20 f21) (g : brΠ A1 B1 f01 f11 f21)
  : refl brΠ A2 B2 f02 f12 f22
      (brtrl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g) g
  ≔ refl brto A2 B2 f02 f12 f22
      (refl brcurry A2 B2 f02 f12 f22 .liftl (brfro A1 B1 f01 f11 f21 g))

def brliftl_eq (A0 A1 :♭| Type) (A2 :♭| Id Type A0 A1)
  (B0 : (x :♭| A0) → Type) (B1 : (x :♭| A1) → Type)
  (B2 : Id Π A2 {_ ↦ Type} {_ ↦ Type} (_ ⤇ refl Type) B0 B1)
  (f00 : (x :♭| A0) → B0 x) (f01 : (x :♭| A1) → B1 x)
  (f02 : refl Π A2 B2 f00 f01) (f10 : (x :♭| A0) → B0 x)
  (f11 : (x :♭| A1) → B1 x) (f12 : refl Π A2 B2 f10 f11)
  (f20 : (x :♭| A0) → B0 x) (f21 : (x :♭| A1) → B1 x)
  (f22 : refl Π A2 B2 f20 f21) (g : brΠ A1 B1 f01 f11 f21)
  : Id
      (refl brΠ A2 B2 f02 f12 f22
         (brtrl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g) g)
      (refl brΠ A2 B2 f02 f12 f22 .liftl g)
      (brliftl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g)
  ≔ refl (brliftl A0 A1 A2 B0 B1 B2 f00 f01 f02 f10 f11 f12 f20 f21 f22 g)
