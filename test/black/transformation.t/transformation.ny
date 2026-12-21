option modal ≔ transformation

def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]
def ▱ (A :▱| DomType) : CodType ≔ data [ ▱. (_ :▱| A) ]

` The 2-cell alpha : ○ ⇒ ▱ induces a function ○ A → ▱ A for every A, relocking the
` ○-locked field of ○ A as the ▱-locked field of ▱ A.
def induced (A :○| DomType) (u : ○ A) : ▱ A ≔ match u [ ○. x ↦ ▱. x ]
