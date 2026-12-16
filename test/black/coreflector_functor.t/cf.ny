option modal ≔ coreflector functor (modalities ≔ ♭ ♮ ○)

` The two coreflectors are renamed ♭ (at DomType) and ♮ (at CodType).

` The counit at each mode.
def εD (A :♭| DomType) (x :♭| A) : A ≔ x

def εC (A :♮| CodType) (x :♮| A) : A ≔ x

` The functor ○ as a modal datatype.
def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]

` The counit at DomType whiskered by ○, and the counit at CodType whiskered by ○.
def ○ε (A :○♭| DomType) (x :○♭| A) : ○ A ≔ ○. x

def ε○ (A :♮○| DomType) (x :♮○| A) : ○ A ≔ ○. x

` The isomorphism ♮○ ≅ ○♭.
def ♮○ (A :♮○| DomType) : CodType ≔ data [ ♮○. (_ :♮○| A) ]

def ○♭ (A :○♭| DomType) : CodType ≔ data [ ○♭. (_ :○♭| A) ]

def to (A :○♭| DomType) (x : ♮○ A) : ○♭ A ≔ match x [ ♮○. y ↦ ○♭. y ]

def fro (A :○♭| DomType) (x : ○♭ A) : ♮○ A ≔ match x [ ○♭. y ↦ ♮○. y ]

` Longer normalizations.
def n1 (A :○♭| DomType) (x :♮♮○♭♭| A) : ○♭ A ≔ ○♭. x

def n2 (A :♮○♭| DomType) (x :○♭| A) : ♮○ A ≔ ♮○. x

def n3 (A :♭♭| DomType) (x :♭| A) : A ≔ x

echo εD

echo εC

echo n1
