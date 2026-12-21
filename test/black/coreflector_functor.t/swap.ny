option modal ≔ coreflector functor (modalcells ≔ ε Δ ε Δ α α)

def ○♭ (A :○♭| DomType) : CodType ≔ data [ ○♭. (_ :○♭| A) ]

def ♭○ (A :♭○| DomType) : CodType ≔ data [ ♭○. (_ :♭○| A) ]

` Both directions of the isomorphism ♭○ ≅ ○♭ are named α, and the locks determine which one is meant.
def to (A :♭○| DomType) (x :♭○| A) : ○♭ A ≔ ○♭. (x #α)

def fro (A :○♭| DomType) (x :○♭| A) : ♭○ A ≔ ♭○. (x #α)

def to_fro (A :♭○| DomType) (x :♭○| A) : ♭○ A ≔ ♭○. (x #α #α)

` In a let-only too.
def to' (A :♭○| DomType) (x :♭○| A) : ○♭ A
  ≔ ○♭.
      (let only B :♭○| DomType ≔ A
       and y :♭○| B ≔ x
       and lock ♭○
       and key α in
       y)
