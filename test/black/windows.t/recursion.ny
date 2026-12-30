option modal ≔ functor (transparent ○ ≔ finitary)

def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]

def ⊥ : DomType ≔ data []

def ⊤ : DomType ≔ data [ star. ]

def B : DomType ≔ data [ t. | f. ]

def ℕ : DomType ≔ data [ zero. | suc. (_ : ℕ) ]

def Eq (A : DomType) (a : A) : A → DomType ≔ data [ rfl. : Eq A a a ]

def EqT (A : DomType) : DomType → DomType ≔ data [ rfl. : EqT A A ]
