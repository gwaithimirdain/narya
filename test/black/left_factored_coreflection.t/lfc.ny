option modal ≔ left factored coreflection

` The counit of ○△ ⊣ □: a ○△□-locked variable can be used directly.
def counit (A :○△□| CodType) (x :○△□| A) : A ≔ x

` The functor ○ as a modal datatype.
def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]

` The counit whiskered by ○, i.e. ○△□○ ⇒ ○.
def counit○ (A :○△□○| DomType) (x :○△□○| A) : ○ A ≔ ○. x

` The unit 1 ⇒ □○△ is an isomorphism.
def □○△ (A : Disc) : Disc ≔ data [ □○△. (_ :□○△| A) ]

def eta (A : Disc) (x : A) : □○△ A ≔ □○△. x

def eta_inv (A : Disc) (x :□○△| A) : A ≔ x

` A longer normalization ○△□○△□ ≅ ○△□, followed by the counit.
def norm (A :○△□○△□| CodType) (x :○△□○△□| A) : A ≔ x

` And one at DomType: △□○△□○ ≅ △□○.
def △□○ (A :△□○| DomType) : DomType ≔ data [ △□○. (_ :△□○| A) ]

def norm2 (A :△□○| DomType) (x :△□○△□○| A) : △□○ A ≔ △□○. x

` The negative □ operator, using the sinister modality ○△.
def □ (A :□| CodType) : Disc ≔ codata [ (_ :○△| _) .□ : A ]

def box (A :□| CodType) (a :□| A) : □ A ≔ [ .□ ↦ a ]

def unbox (A :○△□| CodType) (u :○△| □ A) : A ≔ (u :○△| _) .□

` unbox (box a) reduces to a, with the counit key applied.
def unbox_box (A :○△□| CodType) (a :○△□| A) : Id A (unbox A (box A a)) a
  ≔ refl a
