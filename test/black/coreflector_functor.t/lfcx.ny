option modal ≔ left factored coreflection (modalities ≔ x x ○)

` The counit of ○x ⊣ x: a ○xx-locked variable can be used directly.
def counit (A :○xx| CodType) (x :○xx| A) : A ≔ x

` The functor ○ as a modal datatype.
def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]

` The counit whiskered by ○, i.e. ○xx○ ⇒ ○.
def counit○ (A :○xx○| DomType) (x :○xx○| A) : ○ A ≔ ○. x

` The unit 1 ⇒ x○x is an isomorphism.
def x○x (A : Disc) : Disc ≔ data [ x○x. (_ :x○x| A) ]

def eta (A : Disc) (x : A) : x○x A ≔ x○x. x

def eta_inv (A : Disc) (x :x○x| A) : A ≔ x

` A longer normalization ○xx○xx ≅ ○xx, followed by the counit.
def norm (A :○xx○xx| CodType) (x :○xx○xx| A) : A ≔ x

` And one at DomType: xx○xx○ ≅ xx○.
def xx○ (A :xx○| DomType) : DomType ≔ data [ xx○. (_ :xx○| A) ]

def norm2 (A :xx○| DomType) (x :xx○xx○| A) : xx○ A ≔ xx○. x

` The negative x operator, using the sinister modality ○x.
def x (A :x| CodType) : Disc ≔ codata [ (_ :○x| _) .x : A ]

def box (A :x| CodType) (a :x| A) : x A ≔ [ .x ↦ a ]

def unbox (A :○xx| CodType) (u :○x| x A) : A ≔ (u :○x| _) .x

` unbox (box a) reduces to a, with the counit key applied.
def unbox_box (A :○xx| CodType) (a :○xx| A) : Id A (unbox A (box A a)) a
  ≔ refl a
