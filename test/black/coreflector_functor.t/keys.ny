option modal ≔ coreflector functor

def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]

def ♭○ (A :♭○| DomType) : CodType ≔ data [ ♭○. (_ :♭○| A) ]

def ♭D (A :♭| DomType) : DomType ≔ data [ ♭. (_ :♭| A) ]

def ♭C (A :♭| CodType) : CodType ≔ data [ ♭. (_ :♭| A) ]

` The counit ε at each mode, as an explicit key.
def kD (A :♭♭| DomType) (x :♭♭| A) : ♭D A ≔ ♭. (x #ε)

def kC (A :♭♭| CodType) (x :♭♭| A) : ♭C A ≔ ♭. (x #ε)

` The comultiplication Δ at each mode.
def dD (A :♭| DomType) (x :♭| A) : ♭D (♭D A) ≔ ♭. (♭. (x #Δ))

` The counit at DomType whiskered by ○, and then by the ♭ at CodType.
def k1 (A :○♭| DomType) (x :○♭| A) : ○ A ≔ ○. (x #○.ε)

def k2 (A :♭○♭| DomType) (x :♭○♭| A) : ♭○ A ≔ ♭○. (x #♭.○.ε)
