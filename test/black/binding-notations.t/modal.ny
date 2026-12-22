option modal ≔ spatial

import "modalprelude"

` A modal typed binder
echo (x :♭| A) ⊗ B x

` An anonymous modal variable must still be given its modality, as in a pi-type
echo (_ :♭| A) ⊗ C

` A plain binder accepts a modal ascription
echo ∃ x, B x
echo ∃ (x :♭| A), B x

` A composite modality is compared by its generators, and displayed like the modalities in terms
echo (x :♭♯| A) ⊠ B x
echo (x :♭ ♯| A) ⊠ B x

` An eta-expanded binder has the modality of its slot
axiom P : (x :♭| A) → Type
echo S A P
echo ex P
axiom Q : (x :♭♯| A) → Type
echo T A Q
