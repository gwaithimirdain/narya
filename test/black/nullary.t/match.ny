option parametric p (rel, Br) ≔ 0

axiom X : Type
def L : Type ≔ data [ nil. | cons. (hd : X) (tl : L) ]
def B : Type ≔ data [ t. | f. ]

{` A cube variable has only one face, but is still a cube variable. `}
def cube (x : Br L .) : Br L . ≔ match x [ nil. ⤇ nil. | cons. a y ⤇ y.0 ]

about cube

{` With a non-cube abstraction, that face is an ordinary variable. `}
def noncube (x : Br L .) : Br L . ≔ match x [ nil. ↦ nil. | cons. a y ↦ y ]

about noncube

{` If branches that share a constructor have different abstractions, their order doesn't matter. `}
def mixed1 (x : Br L .) (b : B) : Br L . ≔ match x, b [
| nil., _ ⤇ nil.
| cons. a y, t. ⤇ y.0
| cons. a y, f. ↦ y]

def mixed2 (x : Br L .) (b : B) : Br L . ≔ match x, b [
| nil., _ ⤇ nil.
| cons. a y, f. ↦ y
| cons. a y, t. ⤇ y.0]

{` An anonymous variable is displayed with the name of the constructor's argument, with either abstraction. `}
def anon_cube (x : Br L .) : Br L . ≔ match x [ nil. ⤇ nil. | cons. _ y ⤇ y ]

about anon_cube

def anon_noncube (x : Br L .) : Br L . ≔ match x [ nil. ↦ nil. | cons. _ y ↦ y ]

about anon_noncube
