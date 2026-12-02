In ProofGeneral mode, solving a hole with a tuple whose last field is labeled reports the new holes' offsets relative to the start of the whole term, and an error in such a tuple is located on the whole tuple.

  $ printf 'axiom A : Type\n\f\ndef AB : Type := sig ( fst : A, snd : A )\n\f\ndef x : AB := ?\n\f\nsolve 0 0 := (fst := ?, snd := ?)\n\f\ndef y : A := (fst := A, snd := A)\n\f\n' | narya -proofgeneral | sed -n -e '/\[data\]/,/\[reformat\]/p' -e '/\[errors\]/,/\[narya\]/p'
  [data]
  unparenthesized
  1
  [reformat]
  [data]
  unparenthesized
  2
  [reformat]
  [data]
  unparenthesized
  3
  0 14 15
  [reformat]
  [data]
  unparenthesized
  3
  1 8 9
  2 18 19
  [reformat]
  [errors]
  13 33
  [narya]

When there are comments or extra whitespace before the solving term, the new holes' offsets are relative to the start of all the text after the "≔" and a single space, since that is the text that ProofGeneral inserts in place of the hole.

  $ solve () { printf 'axiom A : Type\n\f\naxiom f : A → A\n\f\ndef x : A ≔ ?\n\f\n%s\n\f\n' "$1" | narya -proofgeneral | sed -n -e 's/^1 \([0-9]* [0-9]*\)$/\1/p'; }
  $ solve 'solve 0 0 := f ?'
  2 3
  $ solve 'solve 0 0 :=   f ?'
  4 5
  $ solve 'solve 0 0 := {` → `} f ?'
  12 13
  $ solve 'solve 0 0 := ` line
  > f ?'
  9 10
  $ solve 'solve 0 0 :=f ?'
  2 3
