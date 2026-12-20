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

Errors in a file that's imported are located on the whole "import" command (once, however many there are), since their offsets into that file mean nothing in the user's buffer.

  $ errors () { printf '%s\n\f\n' "$1" | narya -proofgeneral | sed -n -e '/\[errors\]/,/\[narya\]/p' | sed -e '/\[/d'; }
  $ printf 'axiom A : Type\naxiom a : B\naxiom b : C\n' >unbound.ny
  $ printf 'import "unbound"\n' >indirect.ny
  $ printf 'axiom A : (' >unparsable.ny
  $ printf 'import "nonexistent"\n' >missing.ny
  $ errors 'import "unbound"'
  0 16
  $ errors 'export "unbound" | all  ` comment'
  0 22
  $ errors 'import "indirect"'
  0 17
  $ errors 'import "unparsable"'
  0 19
  $ errors '{` comment `} import "unbound"'
  14 30

The same goes if the file, or one that it imports, doesn't exist.

  $ errors 'import "nonexistent"'
  0 20
  $ errors 'import "missing"'
  0 16

But errors in the text of the "import" command itself are located where they are.

  $ errors 'import "unbound" | bogus'
  17 18
