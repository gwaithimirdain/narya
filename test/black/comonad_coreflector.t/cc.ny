option modal ≔ comonad with coreflector

def ♭ (A :♭| Type) : Type ≔ data [ ♭. (_ :♭| A) ]

def □ (A :□| Type) : Type ≔ data [ □. (_ :□| A) ]

` Both counits let a locked value be used directly.
def ε♭ (A :♭| Type) (x :♭| A) : A ≔ x

def ε□ (A :□| Type) (x :□| A) : A ≔ x

` The comultiplications.
def Δ♭ (A :♭| Type) (u : ♭ A) : ♭ (♭ A) ≔ match u [ ♭. x ↦ ♭. (♭. x) ]

def δ□ (A :□| Type) (u : □ A) : □ (□ A) ≔ match u [ □. x ↦ □. (□. x) ]

` ♭ is idempotent: there is a unique cell ♭♭ ⇒ ♭.
def μ♭ (A :♭| Type) (x :♭♭| A) : ♭ A ≔ ♭. x

` And still a unique one ♭□♭ ⇒ ♭, which discards the □.
def μ♭□♭ (A :♭□♭| Type) (x :♭□♭| A) : ♭ A ≔ ♭. x

` A ♭ can be discarded next to a □, or copied, uniquely.
def ε♭□ (A :♭□| Type) (x :♭□| A) : □ A ≔ □. x

def Δ♭□ (A :♭□| Type) (x :♭□| A) : ♭ (♭ (□ A)) ≔ ♭. (♭. (□. x))

` But □ is not idempotent, so there are two cells □□ ⇒ □, which must be chosen by a key.
axiom A : Type

def first (x :□□| A) : □ A ≔ □. (x #ε□.□)

def second (x :□□| A) : □ A ≔ □. (x #□.ε□)
