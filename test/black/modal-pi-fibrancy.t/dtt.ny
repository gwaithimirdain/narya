option dtt

{` Display type theory. `}

axiom A : Type

axiom D : Disc

axiom B : A → Type

axiom f : (x :△| D) → A

axiom g : (x :△| D) → A

axiom i : Id ((x :△| D) → A) f g

axiom h : (x :△□| A) → A

axiom d : ((x :△□| A) → A)⁽ᵈ⁾ h

axiom k : A → A

axiom kd : (A → A)⁽ᵈ⁾ k

echo refl ((x :△| D) → A) .trr f

echo refl (Id ((x :△| D) → A) f g) .trr i

echo refl (((x :△□| A) → A)⁽ᵈ⁾ h) .trr d

echo refl (((x :△□| A) → A)⁽ᵈ⁾ h) .liftl d

echo refl ((A → A)⁽ᵈ⁾ k) .trr kd

{` The computed values are the expected ones, with the expected types. `}

def ty0 : Type ≔ (x :△| D) → A

def v0 : ty0 ≔ a1 ↦ Id A .trr (f (Id D .trl a1))

def ck0 : Id ty0 (refl ((x :△| D) → A) .trr f) v0 ≔ refl v0

def ty1 : Type
  ≔ {x₀ :△| D} {x₁ :△| D} (x₂ :△| Id D x₀ x₁) →⁽ᵉ⁾ Id A (f x₀) (g x₁)

def v1 : ty1
  ≔ a ⤇
    A⁽ᵉᵉ⁾ (ap f (Id D .liftl a.0)) (ap g (Id D .liftl a.1))
    .trr (i (D⁽ᵉᵉ⁾ (Id D .liftl a.0) (Id D .liftl a.1) .trl a.2))

def ck1 : Id ty1 (refl (Id ((x :△| D) → A) f g) .trr i) v1 ≔ refl v1

def ty2 : Type ≔ (x :△□| A) →⁽ᵈ⁾ A⁽ᵈ⁾ (h x)

def v2 : ty2 ≔ a ↦ A⁽ᵈᵉ⁾ (ap h (Id A .liftl a)) .trr (d (Id A .trl a))

def ck2 : Id ty2 (refl (((x :△□| A) → A)⁽ᵈ⁾ h) .trr d) v2 ≔ refl v2

def ty3 : Type
  ≔ {x₀ :△□| A} {x₁ :△□| A} (x₂ :△□| Id A x₀ x₁)
    →⁽ᵈᵉ⁾ A⁽ᵈᵉ⁾ (ap h x₂)
            (A⁽ᵈᵉ⁾ (ap h (Id A .liftr x₀)) .trl (d (Id A .trr x₀))) (d x₁)

def v3 : ty3
  ≔ a ⤇
    A⁽ᵈᵉᵉ⁾ (h⁽ᵉᵉ⁾ (sym (A⁽ᵉᵉ⁾ a.2 (Id A .liftr a.0) .liftr (refl a.0))))
        (A⁽ᵈᵉᵉ⁾ (h⁽ᵉᵉ⁾ (A⁽ᵉᵉ⁾ .liftr.1 (refl a.0)))
         .trl.1 (ap d (A⁽ᵉᵉ⁾ .trr.1 (refl a.0))))
        (ap d (A⁽ᵉᵉ⁾ a.2 (Id A .liftr a.0) .trr (refl a.0)))
    .trl (A⁽ᵈᵉ⁾ (ap h (Id A .liftr a.0)) .liftl (d (Id A .trr a.0)))

def ck3 : Id ty3 (refl (((x :△□| A) → A)⁽ᵈ⁾ h) .liftl d) v3 ≔ refl v3

def ty4 : Type ≔ {𝑥₀ : A} (𝑥₁ : A⁽ᵈ⁾ 𝑥₀) →⁽ᵈ⁾ A⁽ᵈ⁾ (k 𝑥₀)

def v4 : ty4
  ≔ a ⤇
    A⁽ᵈᵉ⁾ (ap k (Id A .liftl a.0))
    .trr (kd (A⁽ᵈᵉ⁾ (Id A .liftl a.0) .trl a.1))

def ck4 : Id ty4 (refl ((A → A)⁽ᵈ⁾ k) .trr kd) v4 ≔ refl v4
