option modal ≔ coreflector functor

axiom S : (X :♭| CodType) → ((x :♭| X) → CodType) → CodType

notation(1) (x :♭| X) "⊗" Y … ≔ S X (x ↦ Y)

axiom T : (X :♭| DomType) → ((x :♭| X) → DomType) → DomType

notation(1) (x :♭| X) "⊠" Y … ≔ T X (x ↦ Y)

axiom U : (X :○♭| DomType) → ((x :○♭| X) → CodType) → CodType

notation(1) (x :○♭| X) "⊙" Y … ≔ U X (x ↦ Y)
