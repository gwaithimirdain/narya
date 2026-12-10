  $ narya -v gwpt.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ gwpt
  
   ￫ info[I0000]
   ￮ constant counit defined
  
   ￫ info[I0000]
   ￮ constant □△ defined
  
   ￫ info[I0000]
   ￮ constant eta defined
  
   ￫ info[I0000]
   ￮ constant epsilon defined
  
   ￫ info[I0000]
   ￮ constant ◇∇ defined
  
   ￫ info[I0000]
   ￮ constant epsilon_inv defined
  
   ￫ info[I0000]
   ￮ constant theta defined
  
   ￫ info[I0000]
   ￮ constant phi defined
  
   ￫ info[I0000]
   ￮ constant isos defined
  
   ￫ info[I0000]
   ￮ constant ∇◇ defined
  
   ￫ info[I0000]
   ￮ constant eta' defined
  
   ￫ info[I0000]
   ￮ constant ∇□△◇ defined
  
   ￫ info[I0000]
   ￮ constant eta'2 defined
  
   ￫ info[I0000]
   ￮ constant boxdia defined
  
   ￫ info[I0000]
   ￮ constant trinab defined
  
   ￫ info[I0000]
   ￮ constant trinab2 defined
  
   ￫ info[I0000]
   ￮ constant □ defined
  
   ￫ info[I0000]
   ￮ constant box defined
  
   ￫ info[I0000]
   ￮ constant unbox defined
  
   ￫ info[I0000]
   ￮ constant unbox_box defined
  
   ￫ info[I0000]
   ￮ constant ∇ defined
  
   ￫ info[I0000]
   ￮ constant nab defined
  
   ￫ info[I0000]
   ￮ constant unnab defined
  
   ￫ info[I0000]
   ￮ constant unnab_nab defined
  
   ￫ info[I0000]
   ￮ constant ∇′ defined
  
   ￫ info[I0000]
   ￮ constant nab_unnab defined
  
   ￫ info[I0000]
   ￮ constant nab_eta defined
  
   ￫ info[I0000]
   ￮ constant ∇□ defined
  
   ￫ info[I0000]
   ￮ constant mk defined
  
   ￫ info[I0000]
   ￮ constant unmk defined
  
   ￫ info[I0000]
   ￮ constant unmk_mk defined
  

The unit of ◇ ⊣ ∇ is not invertible: there is no 2-cell ∇◇ ⇒ 1.

  $ narya gwpt.ny -e "def bad (A : Type) (x : ∇◇ | A) : A ≔ x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad (A : Type) (x : ∇◇ | A) : A ≔ x
     ^ use of ∇◇ variable behind id lock requires a key
  
  [1]

There is no 2-cell 1 ⇒ △□.  But there is a 2-cell □△ ⇒ 1, although the
adjunction △ ⊣ □ is not otherwise constrained: the induced strand □ ⇒ ◇ followed
by the isomorphism ◇△ ≅ 1.

  $ narya gwpt.ny -e "def notbad2 (A : □△ | Disc) (x : □△ | A) : A ≔ x"

  $ narya gwpt.ny -e "def bad3 (A : Type) : Type ≔ data [ bad3. (_ : △□ | A) ]"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad3 (A : Type) : Type ≔ data [ bad3. (_ : △□ | A) ]
     ^ use of id variable behind △□ lock requires a key
  
  [1]

The induced 2-cells go from □ to ◇ and from △ to ∇, not the other way.

  $ narya gwpt.ny -e "def bad4 (X :◇| Type) : Disc ≔ data [ bad4. (_ : □ | X) ]"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad4 (X :◇| Type) : Disc ≔ data [ bad4. (_ : □ | X) ]
     ^ use of ◇ variable behind □ lock requires a key
  
  [1]

  $ narya gwpt.ny -e "def bad5 (X :∇| Disc) : Type ≔ data [ bad5. (_ : △ | X) ]"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def bad5 (X :∇| Disc) : Type ≔ data [ bad5. (_ : △ | X) ]
     ^ use of ∇ variable behind △ lock requires a key
  
  [1]

There are two distinct 2-cells △□ ⇒ ∇◇: the counit ε followed by the unit η',
or the two induced strands □ ⇒ ◇ and △ ⇒ ∇ side by side.  So an implicit key
cannot be inserted.

  $ narya gwpt.ny -e "def amb (A :△□| Type) (x : △□ | A) : ∇◇ A ≔ ∇◇. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def amb (A :△□| Type) (x : △□ | A) : ∇◇ A ≔ ∇◇. x
     ^ use of △□ variable behind ∇◇ lock requires a key
  
  [1]

Likewise there are two distinct 2-cells △□ ⇒ ∇□△◇.

  $ narya gwpt.ny -e "def amb2 (A :△□| Type) (x :△□| A) : ∇□△◇ A ≔ ∇□△◇. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def amb2 (A :△□| Type) (x :△□| A) : ∇□△◇ A ≔ ∇□△◇. x
     ^ use of △□ variable behind ∇□△◇ lock requires a key
  
  [1]

There are also two distinct 2-cells △□△□ ⇒ 1: the counit ε applied twice, or
the cell □△ ⇒ 1 applied in the middle followed by ε.  These can differ, for
instance in nullary semi-cubical sets (families of sets Xₙ with actions of the
symmetric groups Sₙ), where (△A)ₙ = A, □X = Πₙ Fix(Xₙ), and ◇X = X₀: then the
first projects the nth component twice from Πₖ Fix(Πₙ Fix(Xₙ)), while the
second projects the 0th component of the outer product and the nth of the
inner one.

  $ narya gwpt.ny -e "def counit2 (A :△□△□| Type) (x :△□△□| A) : A ≔ x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def counit2 (A :△□△□| Type) (x :△□△□| A) : A ≔ x
     ^ use of △□△□ variable behind id lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def counit2 (A :△□△□| Type) (x :△□△□| A) : A ≔ x
     ^ use of △□△□ variable behind id lock requires a key
  
  [1]

And the walking-adjunction ambiguity of the two whiskered units □△ ⇒ □△□△ is
still present.

  $ narya gwpt.ny -e "def amb3 (A : Disc) (x :□△| A) : □△ (□△ A) ≔ □△. (□△. x)"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def amb3 (A : Disc) (x :□△| A) : □△ (□△ A) ≔ □△. (□△. x)
     ^ use of □△ variable behind □△□△ lock requires a key
  
  [1]

A nest of keys applied to a variable is displayed unless its composite is the
key that would be inserted on the variable, even if each key is the unique cell
between its endpoints: here the composite differs from the identity.

  $ narya -e "option modal ≔ gwpt axiom A : Disc" -e "axiom P : (_ :□△| A) → Disc" -e "def t1 (y :□△| A) : Disc ≔ P (y #□⇨◇.△ #◇△⇨1 #1⇨□△)" -e "about t1" -e "def t2 (y :□△| A) : Id Disc (t1 y) (P y) ≔ refl _"
  y ↦ P (y #□⇨◇.△ #◇△⇨1 #1⇨□△)
    : (y :□△| A) → Disc
  
   ￫ error[E0401]
   ￭ command-line exec string
   1 | def t2 (y :□△| A) : Id Disc (t1 y) (P y) ≔ refl _
     ^ term synthesized type
         Disc⁽ᵉ⁾ (P y) (P y)
       but is being checked against type
         Disc⁽ᵉ⁾ (P (y #◇△⇨1 #□⇨◇.△ #1⇨□△.□△)) (P y)
       unequal head terms:
         y
       does not equal
         y #◇△⇨1 #□⇨◇.△ #1⇨□△.□△
  
  [1]
