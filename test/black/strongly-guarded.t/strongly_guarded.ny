option modal ≔ strongly guarded

{` The later modality, defined positively, and negatively using its left adjoint ◀. `}

def ▶ (A :▶| Timed) : Timed ≔ data [ ▶. (_ :▶| A) ]

def ▶' (A :▶| Timed) : Timed ≔ codata [ (_ :◀| _) .▶ : A ]

def later_neg (A :▶| Timed) (a : ▶ A) : ▶' A ≔ match a [
| ▶. a ↦ [ .▶ ↦ a ]]

{` The cell 1 ⇒ ▶ and its mate ◀ ⇒ 1. `}

def next (A : Timed) (x : A) : ▶ A ≔ ▶. x

def ◀ (A :◀| Timed) : Timed ≔ data [ ◀. (_ :◀| A) ]

def previous (A :◀| Timed) (x : ◀ A) : A ≔ match x [ ◀. x ↦ x ]

{` The unit 1 ⇒ ▶◀ and the isomorphism ◀▶ ≅ 1 `}

def unit (A : Timed) (x : A) : ▶ (◀ A) ≔ ▶. (◀. x)

def counit (A : Timed) (x : ◀ (▶ A)) : A ≔ match x [
| ◀. y ↦ match y [ ▶. z ↦ z ]]

def counit_inv (A : Timed) (x : A) : ◀ (▶ A) ≔ ◀. (▶. x)

{` The modalities to and from Type `}

def ■ (A :■| Timed) : Type ≔ codata [ (_ :▲| _) .■ : A ]

def ▲ (A :▲| Type) : Timed ≔ codata [ (_ :◆| _) .▲ : A ]

def ▲pos (A :▲| Type) : Timed ≔ data [ ▲. (_ :▲| A) ]

def ◆ (A :◆| Timed) : Type ≔ data [ ◆. (_ :◆| A) ]

{` The limit doesn't see shifts: ■▶ ≅ ■ and ■◀ ≅ ■ `}

def ■▶_to (A :■| Timed) (x :■▶| A) : ■ A ≔ [ .■ ↦ x ]

def ■▶_from (A :■| Timed) (x :■| A) : ■ (▶ A) ≔ [ .■ ↦ ▶. x ]

def ■◀_to (A :■| Timed) (x :■◀| A) : ■ A ≔ [ .■ ↦ x ]

def ■◀_from (A :■| Timed) (x :■| A) : ■ (◀ A) ≔ [ .■ ↦ ◀. x ]

{` The projections lim A → ... → A₁ → A₀ → 1, where Aₙ is ◆◀ⁿA and 1 is ◆▶A. `}

def lim_to_1 (A :■| Timed) (x :■| A) : ◆ (◀ A) ≔ ◆. (◀. x)

def 1_to_0 (A :◆◀| Timed) (x :◆◀| A) : ◆ A ≔ ◆. x

def 0_to_1 (A :◆| Timed) (x :◆| A) : ◆ (▶ A) ≔ ◆. (▶. x)

{` The functor ◆▶ is constant: it can be composed with anything on the right. `}

def ■pos (A :■| Timed) : Type ≔ data [ ■. (_ :■| A) ]

def const▶ (A :◆▶| Timed) (x :◆▶| A) : ◆ (▶ (▶ A)) ≔ ◆. (▶. (▶. x))

def const◀ (A :◆▶| Timed) (x :◆▶| A) : ◆ (▶ (◀ A)) ≔ ◆. (▶. (◀. x))

def const▲◆ (A :◆▶| Timed) (x :◆▶| A) : ◆ (▶ (▲pos (◆ A)))
  ≔ ◆. (▶. (▲. (◆. x)))

def const▲■ (A :◆▶| Timed) (x :◆▶| A) : ◆ (▶ (▲pos (■pos A)))
  ≔ ◆. (▶. (▲. (■. x)))

{` The special isomorphism ▶▲◆▶ ≅ ▲◆▶ `}

def special_to (A :▶▲◆▶| Timed) (x :▶▲◆▶| A) : ▲pos (◆ (▶ A))
  ≔ ▲. (◆. (▶. x))

def special_from (A :▲◆▶| Timed) (x :▲◆▶| A) : ▶ (▲pos (◆ (▶ A)))
  ≔ ▶. (▲. (◆. (▶. x)))

{` Composites of left adjoints are sinister, such as ▲◆◀ ⊣ ▶▲■ and ◆◀◀ ⊣ ▶▶▲. `}

def ▶▲■ (A :▶▲■| Timed) : Timed ≔ codata [ (_ :▲◆◀| _) .pr : A ]

def ▶▲■_in (A :▶▲■| Timed) (a :▶▲■| A) : ▶▲■ A ≔ [ .pr ↦ a ]

def ▶▲■_out (A :▲◆◀▶▲■| Timed) (u :▲◆◀| ▶▲■ A) : A ≔ (u :▲◆◀| _) .pr

def ▶▲■_beta (A :■| Timed) (a :■| A) : ■ (Id A (▶▲■_out A (▶▲■_in A a)) a)
  ≔ [ .■ ↦ refl a ]

def ▶▶▲ (A :▶▶▲| Type) : Timed ≔ codata [ (_ :◆◀◀| _) .pr : A ]

def ▶▶▲_in (A :▶▶▲| Type) (a :▶▶▲| A) : ▶▶▲ A ≔ [ .pr ↦ a ]

def ▶▶▲_out (A :◆◀◀▶▶▲| Type) (u :◆◀◀| ▶▶▲ A) : A ≔ (u :◆◀◀| _) .pr

{` Windowed matches: ◀ can be a window for nonrecursive datatypes, while ▲ and ◆ can be a window for anything. `}

def ℕ : Timed ≔ data [ zero. | suc. (_ : ℕ) ]

def Bool : Timed ≔ data [ true. | false. ]

def not◀ (b :◀| Bool) : Bool ≔ match b [ true. ↦ false. | false. ↦ true. ]

def W (A : Timed) (B : A → Timed) : Timed ≔ data [
| sup. (a : A) (f : B a → W A B) ]

def root (A :◆| Timed) (B :◆| A → Timed) (w :◆| W A B) : ◆ A ≔ match w [
| sup. a f ↦ ◆. a]
