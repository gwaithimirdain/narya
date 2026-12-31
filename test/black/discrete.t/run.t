The nonparametric comonad mode theory requires a direction of parametricity.

  $ narya -e "option modal ≔ coreflector (discrete ≔ p) echo 1"
   ￫ error[E2325]
   ￭ command-line exec string
   1 | option modal ≔ coreflector (discrete ≔ p) echo 1
     ^ 'discrete' clause names direction p, but there is no 'parametric' setting for it
  
  [1]

The comonad structure typechecks, and the modal type is parametrically trivial.

  $ narya -v discrete.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ coreflector (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant f defined
  
   ￫ info[I0000]
   ￮ constant ♭ defined
  
   ￫ info[I0000]
   ￮ constant ♭map defined
  
   ￫ info[I0000]
   ￮ constant ε defined
  
   ￫ info[I0000]
   ￮ constant δ defined
  
   ￫ info[I0000]
   ￮ constant T defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant Br_♭ defined
  
   ￫ info[I0000]
   ￮ constant Br_♭_trivial defined
  
   ￫ info[I0000]
   ￮ constant eqd defined
  
   ￫ info[I0000]
   ￮ constant Br_♭_trivial2 defined
  

Using a ♭-locked variable without a key requires the counit key.

  $ narya discrete.ny -e "def g (A : Type) (x : A) : A ≔ f A x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def g (A : Type) (x : A) : A ≔ f A x
     ^ use of id variable behind ♭ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def g (A : Type) (x : A) : A ≔ f A x
     ^ use of id variable behind ♭ lock requires a key
  
  [1]

The reflexivity of the *modal* family ♭ has a *filtered* domain: instead of the
usual square of arguments, it takes a single (A :♭| Type), because ♭ removes the
parametric dimension.

  $ narya discrete.ny -e "echo rel ♭"
  ♭⁽ᵖ⁾
    : (A :♭| Type) →⁽ᵖ⁾ Type⁽ᵖ⁾ (♭ A) (♭ A)
  

By contrast, the reflexivity of the *non-modal* family T has the usual full
square domain {A₀} {A₁} (A₂).

  $ narya discrete.ny -e "echo rel T"
  T⁽ᵖ⁾
    : {A₀ : Type} {A₁ : Type} (A₂ : Type⁽ᵖ⁾ A₀ A₁) →⁽ᵖ⁾ Type⁽ᵖ⁾ (T A₀) (T A₁)
  

The filtered reflexivity computes correctly when applied to an argument.

  $ narya discrete.ny -e "echo rel ♭ Type"
  ♭⁽ᵖ⁾ Type
    : Type⁽ᵖ⁾ (♭ Type) (♭ Type)
  

The filtered higher pi-type can be written explicitly, and refl ♭ checks
against it.

  $ narya -v discrete.ny -e "def rT : (A :♭| Type) →⁽ᵖ⁾ Type⁽ᵖ⁾ (♭ A) (♭ A) ≔ rel ♭"
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ coreflector (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant f defined
  
   ￫ info[I0000]
   ￮ constant ♭ defined
  
   ￫ info[I0000]
   ￮ constant ♭map defined
  
   ￫ info[I0000]
   ￮ constant ε defined
  
   ￫ info[I0000]
   ￮ constant δ defined
  
   ￫ info[I0000]
   ￮ constant T defined
  
   ￫ info[I0000]
   ￮ constant eq defined
  
   ￫ info[I0000]
   ￮ constant Br_♭ defined
  
   ￫ info[I0000]
   ￮ constant Br_♭_trivial defined
  
   ￫ info[I0000]
   ￮ constant eqd defined
  
   ￫ info[I0000]
   ￮ constant Br_♭_trivial2 defined
  
   ￫ info[I0000]
   ￮ constant rT defined
  

Iterated reflexivity keeps the filtered single-variable domain.

  $ narya discrete.ny -e "echo rel (rel ♭)"
  ♭⁽ᵖᵖ⁾
    : (A :♭| Type) →⁽ᵖᵖ⁾ Type⁽ᵖᵖ⁾ (♭⁽ᵖ⁾ A) (♭⁽ᵖ⁾ A) (♭⁽ᵖ⁾ A) (♭⁽ᵖ⁾ A)
  


Reflexivity of modal *lambdas* (not just constants) also reads back with a
filtered domain, and computes when applied.

  $ narya discrete.ny -e "echo rel ((A : ♭| Type) ↦ A)"
  A ↦ Br A
    : (A :♭| Type) →⁽ᵖ⁾ Type⁽ᵖ⁾ A A
  

  $ narya discrete.ny -e "echo rel ((A : ♭| Type) ↦ ♭ A)"
  A ↦ ♭⁽ᵖ⁾ A
    : (A :♭| Type) →⁽ᵖ⁾ Type⁽ᵖ⁾ (♭ A) (♭ A)
  

  $ narya discrete.ny -e "echo rel ((A : ♭| Type) ↦ ♭ A) Type"
  ♭⁽ᵖ⁾ Type
    : Type⁽ᵖ⁾ (♭ Type) (♭ Type)
  

  $ narya discrete.ny -e "echo rel (rel ((A : ♭| Type) ↦ ♭ A))"
  A ↦ ♭⁽ᵖᵖ⁾ A
    : (A :♭| Type) →⁽ᵖᵖ⁾ Type⁽ᵖᵖ⁾ (♭⁽ᵖ⁾ A) (♭⁽ᵖ⁾ A) (♭⁽ᵖ⁾ A) (♭⁽ᵖ⁾ A)
  

Matching against a higher-dimensional datatype that was discretely filtered down to dimension 0 does not require a cube match.

  $ narya -v -e "option parametric p (rel, Br) ≔ 2 and modal ≔ coreflector (discrete ≔ p) def ♭ (A :♭| Type) : Type ≔ data [ ♭. (_ :♭| A) ] def f (A :♭| Type) (x0 x1 : ♭ A) (x2 : Br (♭ A) x0 x1) : ♭ A ≔ match x2 [ ♭. u ↦ ♭. u ] def g (A :♭| Type) (x0 x1 : ♭ A) (x2 : Br (♭ A) x0 x1) : ♭ A ≔ match x2 [ ♭. u ⤇ ♭. u ]"
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ coreflector (discrete ≔ p)
  
   ￫ info[I0000]
   ￮ constant ♭ defined
  
   ￫ info[I0000]
   ￮ constant f defined
  
   ￫ info[I0000]
   ￮ constant g defined
  


If there is a 2-cell from a non-discrete modality (such as an identity) to a discrete one (such as △◇), then the arity of parametricity must be 1 in order to have a canonical result to compute expressions like this to.

  $ narya discrete_unary.ny
  rel (x ↦ f x (a x)) x₁
    : Br B (f x₀ (a x₀))
  
  rel f x₁ (a x₀)
    : Br B (f x₀ (a x₀))
  
