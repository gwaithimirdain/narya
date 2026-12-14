The reformatted terms that are returned to ProofGeneral by "solve" and "split" include any comments before and after the term supplied by the user, since they are inserted in place of the hole that contained those comments.

  $ cat >pg.sh <<'EOF'
  > # Run one command in ProofGeneral mode after some definitions containing holes, and print its reformatting.
  > reformat () {
  >   printf 'axiom A : Type\n\f\naxiom f : A → A\n\f\ndef N : Type ≔ data [ z. | s. (_ : N) ]\n\f\ndef g : A → A ≔ ?\n\f\ndef h (u : N) : A ≔ f ?\n\f\n%s\n\f\n' "$1" | narya -proofgeneral | tr -d '\f' | sed -e 's/\[narya\]$//' | awk '/\[reformat\]/ { out = ""; next } { out = out $0 "\n" } END { printf "%s", out }'
  > }
  > # Do that, and then check that the result is unchanged by reformatting it again.  We erase the hole numbers, since they can't be read back in.
  > twice () {
  >   reformat "$1$2" | sed -e 's/⁇[0-9]*¿ʔ/?/' >once
  >   reformat "$1$(cat once)" | sed -e 's/⁇[0-9]*¿ʔ/?/' >again
  >   cat once
  >   diff once again
  > }
  > EOF
  $ . ./pg.sh

Solving a hole with comments around the term:

  $ twice 'solve 0 0 ≔ ' '` line
  > f'
  ` line
  f
  $ twice 'solve 0 0 ≔ ' '{` block `} f'
  {` block `} f
  $ twice 'solve 0 0 ≔ ' '{` block `} f {` after `}'
  {` block `} f {` after `}
  
  $ twice 'solve 0 0 ≔ ' '` line
  > 
  > {` block `}
  > f ` after'
  ` line
  
  {` block `}
  f ` after
  

Newlines before the first comment, or before the term if there are no comments, are dropped.

  $ twice 'solve 0 0 ≔ ' '
  > 
  > ` line
  > f'
  ` line
  f
  $ twice 'solve 0 0 ≔ ' '
  > 
  > f'
  f

When the term has to be parenthesized, the comments before it go outside the parentheses.

  $ reformat 'solve 1 0 ≔ ` line
  > f ?'
  ` line
  (f ⁇2¿ʔ)
  $ reformat 'solve 1 0 ≔ {` block `} f ?'
  {` block `} (f ⁇2¿ʔ)

Splitting on the goal:

  $ reformat 'split 0 ≔ ` line
  > _'
  ` line
  𝑥 ↦ ?
  $ reformat 'split 0 ≔ {` block `} _ {` after `}'
  {` block `} 𝑥 ↦ ? {` after `}
  

Splitting on a term:

  $ reformat 'split 1 ≔ ` line
  > u'
  ` line
  match u [ z. ↦ ? | s. 𝑥 ↦ ? ]
  $ reformat 'split 1 ≔ {` block `} u {` after `}'
  {` block `} match u {` after `}
              [ z. ↦ ? | s. 𝑥 ↦ ? ]

And without any comments:

  $ reformat 'split 0 ≔ _'
  𝑥 ↦ ?
  $ reformat 'split 1 ≔ u'
  match u [ z. ↦ ? | s. 𝑥 ↦ ? ]
