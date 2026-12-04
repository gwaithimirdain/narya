option parametric p (rel, Br) ≔ 2
option modal ≔ functor (transparent ○ ≔ nonrecursive)

def Gel (A B : DomType) (R : A → B → DomType) : Br DomType A B
  ≔ sig (
  a .ungel : R a.0 a.1 )

def ⊥ : DomType ≔ data []

def ⊤ : DomType ≔ sig ()

def ⊤eq⊥ : Br DomType ⊤ ⊥ ≔ Gel ⊤ ⊥ [ ]

def ○ (A :○| DomType) : CodType ≔ data [ ○. (_ :○| A) ]

def foo : ((_ :○| ⊤eq⊥) ⇒ rel (○ DomType)) (x ↦ ○. DomType) (x ↦ ○. DomType) ≔ [ ]
