A term that solves a hole interactively is parenthesized if it would not parse correctly in the position of the hole.  This depends not only on the tightness of notations surrounding the hole, but also on the tokens that would end a term there, such as the next token of an enclosing notation (issue #125).  Each solve below shows whether the term was parenthesized and its reformatted version.

Holes in a solution are in the situation where the solution will be inserted: in the position of the hole if it isn't parenthesized (as in x7, so that solving the new hole there requires parentheses), and inside the parentheses if it is (as in x8, so that solving the new hole doesn't require parentheses).

  $ for c in 'def B : Type ≔ data [ t. | f. ]' 'axiom g : B → B → B' \
  >   'def C (a b : B) : Type ≔ data [ e. | tr. (c : B) (_ : C a c) (_ : C c b) ]' 'def interp (a b : B) (p : C a b) : B ≔ a' \
  >   'notation(1) a "≡⟨" p "⟩" b "∎" ≔ interp a b p' 'notation(2) … p "⟩" c "≡⟨" q ≔ tr. c p q' \
  >   'notation(1) … x "|" y ≔ g x y' 'notation(1) … x "+" y ≔ g x y' \
  >   'def x0 : B ≔ t. ≡⟨ ? ⟩ f. ∎' 'solve 0 ≔ e. ⟩ t. ≡⟨ e.' \
  >   'def x1 : B ≔ t. ≡⟨ ? ⟩ f. ∎' 'solve 1 ≔ e.' \
  >   'def x2 : B → B ≔ b ↦ match b [ t. ↦ ? | f. ↦ t. ]' 'solve 2 ≔ t. | f.' \
  >   'def x3 : B → B ≔ b ↦ match b [ t. ↦ ? | f. ↦ t. ]' 'solve 3 ≔ t. + f.' \
  >   'def x4 : B → B → B ≔ b ↦ match b [ t. ↦ c ↦ ? | f. ↦ c ↦ t. ]' 'solve 4 ≔ c | f.' \
  >   'def x5 : B → B → B ≔ b ↦ match b [ t. ↦ c ↦ ? | f. ↦ c ↦ t. ]' 'solve 5 ≔ c + f.' \
  >   'def x6 : B ≔ ?' 'solve 6 ≔ t. | f.' \
  >   'def x7 : B → B → B ≔ b ↦ match b [ t. ↦ ? | f. ↦ c ↦ t. ]' 'solve 7 ≔ c ↦ ?' 'solve 8 ≔ c | f.' \
  >   'def x8 : B → B ≔ b ↦ match b [ t. ↦ ? | f. ↦ t. ]' 'solve 9 ≔ ? | f.' 'solve 10 ≔ t. | t.'; do printf '%s\n\f\n' "$c"; done > input

  $ narya -proofgeneral < input | tr '\f' '\n' | awk '/hole solved/ { s = 1 } /^(un)?parenthesized$/ { p = $0 } s && r && $0 != "" { print p ": " $0; s = 0 } { r = ($0 == "[reformat]") || (r && $0 == "") }'
  parenthesized: (e. ⟩ t. ≡⟨ e.)
  unparenthesized: e.
  parenthesized: (t. | f.)
  unparenthesized: t. + f.
  parenthesized: (c | f.)
  unparenthesized: c + f.
  unparenthesized: t. | f.
  unparenthesized: c ↦ ⁇8¿ʔ
  parenthesized: (c | f.)
  parenthesized: (⁇10¿ʔ | f.)
  unparenthesized: t. | t.

The parenthesized solutions parse in place, while the unparenthesized one would not.

  $ cat >sols.ny <<EOF
  > def B : Type ≔ data [ t. | f. ]
  > axiom g : B → B → B
  > def C (a b : B) : Type ≔ data [ e. | tr. (c : B) (_ : C a c) (_ : C c b) ]
  > def interp (a b : B) (p : C a b) : B ≔ a
  > notation(1) a "≡⟨" p "⟩" b "∎" ≔ interp a b p
  > notation(2) … p "⟩" c "≡⟨" q ≔ tr. c p q
  > notation(1) … x "|" y ≔ g x y
  > def x0 : B ≔ t. ≡⟨ (e. ⟩ t. ≡⟨ e.) ⟩ f. ∎
  > def x2 : B → B ≔ b ↦ match b [ t. ↦ (t. | f.) | f. ↦ t. ]
  > def x4 : B → B → B ≔ b ↦ match b [ t. ↦ c ↦ (c | f.) | f. ↦ c ↦ t. ]
  > def x8 : B → B ≔ b ↦ match b [ t. ↦ (t. | t. | f.) | f. ↦ t. ]
  > EOF

  $ narya -no-write-compiled sols.ny

  $ cat >nosols.ny <<EOF
  > def B : Type ≔ data [ t. | f. ]
  > def C (a b : B) : Type ≔ data [ e. | tr. (c : B) (_ : C a c) (_ : C c b) ]
  > def interp (a b : B) (p : C a b) : B ≔ a
  > notation(1) a "≡⟨" p "⟩" b "∎" ≔ interp a b p
  > notation(2) … p "⟩" c "≡⟨" q ≔ tr. c p q
  > def x0 : B ≔ t. ≡⟨ e. ⟩ t. ≡⟨ e. ⟩ f. ∎
  > EOF

  $ narya -no-write-compiled nosols.ny
   ￫ error[E0200]
   ￭ $TESTCASE_ROOT/nosols.ny
   7 | ‹EOF›
     ^ parse error: invalid syntax
  
  [1]
