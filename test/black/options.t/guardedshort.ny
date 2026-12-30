option guarded

import "guardedlong"

def previous (A :◀| Timed) (x : ◀ A) : A ≔ match x [ ◀. x ↦ x ]

echo previous
