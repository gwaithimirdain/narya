The univalence proof of hct-hott.t (trimmed to what it uses), in a theory with a second direction of parametricity q.  The fibrancy predicate also has a field idq.q for q, as built-in fibrancy would have for every direction.  The 1-1 correspondences of the univalence data mention only p, but they still lift to the instantiations of q-bridges (is11_Qr), by the proof of is11_Id with the instantiation done in q and the cross-direction permutation ⁽²¹⁾ in place of sym.  So univalence holds for fibrant types that are fibrant in q too.

We make external copies of each version before running anything, since running narya reformats the files in place.

  $ cp -r binary binary-external
  $ sed -i.bak 's/^and parametric q (qrel, Qr) ≔ 2$/and parametric q (qrel, Qr) ≔ 2 (external) and modal ≔ adjunction (discrete ≔ q)/' binary-external/*.ny
  $ cp -r unary unary-external
  $ sed -i.bak 's/^and parametric q (qrel, Qr) ≔ 1$/and parametric q (qrel, Qr) ≔ 1 (external) and modal ≔ adjunction (discrete ≔ q)/' unary-external/*.ny

A binary direction q:

  $ cd binary
  $ narya univalence.ny -v 2>&1 | grep -E 'options set|is11_Qr|univalence_11' | uniq
   ￮ options set: parametric p (rel, Br) ≔ 2, parametric q (qrel, Qr) ≔ 2, modal ≔ trivial
   ￮ constant is11_Qr defined
   ￮ constant univalence_11 defined

A unary direction q:

  $ cd ../unary
  $ narya univalence.ny -v 2>&1 | grep -E 'options set|is11_Qr|univalence_11' | uniq
   ￮ options set: parametric p (rel, Br) ≔ 2, parametric q (qrel, Qr) ≔ 1, modal ≔ trivial
   ￮ constant is11_Qr defined
   ￮ constant univalence_11 defined

External directions q, which require a mode theory with a parametric locker.  The proofs go through unchanged: they apply q-degeneracies only to closed constants (like qrel is11) and, implicitly, to the context of a q-method of a comatch, and the cross-direction permutations ⁽²¹⁾ are not degeneracies.

  $ cd ../binary-external
  $ narya univalence.ny -v 2>&1 | grep -E 'options set|is11_Qr|univalence_11' | uniq
   ￮ options set: parametric p (rel, Br) ≔ 2, parametric q (qrel, Qr) ≔ 2 (external), modal ≔ adjunction (discrete ≔ q)
   ￮ constant is11_Qr defined
   ￮ constant univalence_11 defined

  $ cd ../unary-external
  $ narya univalence.ny -v 2>&1 | grep -E 'options set|is11_Qr|univalence_11' | uniq
   ￮ options set: parametric p (rel, Br) ≔ 2, parametric q (qrel, Qr) ≔ 1 (external), modal ≔ adjunction (discrete ≔ q)
   ￮ constant is11_Qr defined
   ￮ constant univalence_11 defined
