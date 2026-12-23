Higher Observational Type Theory
================================

Although, as we have seen, Narya implements various different higher type theories, its original *raison d'être* has Higher Observational Type Theory (HOTT), a computational version of Homotopy Type Theory (HoTT) in which the identity types are defined "observationally".  Unlike directions of parametricity, HOTT is always enabled, and we have already seen its notation and basic behavior in :ref:`Observational higher dimensions`.  We now describe the two special features of the HOTT direction that make its ``Id`` types behave like equality.

Transport and lifting
^^^^^^^^^^^^^^^^^^^^^

The first special feature of HOTT is that higher-dimensional types can be treated also like codata, with four one-dimensional higher fields (as in :ref:`Higher coinductive types`):

- ``trr``: transport left to right
- ``liftr``: path-lifting left to right
- ``trl``: transport right to left
- ``liftl``: path-lifting right to left

Saying that these are one-dimensional higher fields means that they can only be projected out of a higher-dimensional type, and more generally that each of them has *n* instances when applied to a type with *n* ``e`` dimensions.  The simplest and most common case is a one-dimensional type, that is an equality in the universe.  In this case, the types of these fields are as follows: given ``A₂ : Id Type A₀ A₁``, we have

.. code-block:: none

   A₂ .trr : A₀ → A₁
   A₂ .liftr : (x₀ : A₀) → A₂ x₀ (A₂ .trr x₀)
   A₂ .trl : A₁ → A₀
   A₂ .liftr : (x₁ : A₁) → A₂ (A₂ .trl x₁) x₁

More verbosely, these fields can also be denoted ``.trr.1`` and so on.  For a higher-dimensional type, the fields are numbered by dimension and yield "uniform" versions of these operations acting from one face to the opposite face.  For instance, given ``A₂₂ : Type⁽ᵉᵉ⁾ A₀₂ A₁₂ A₂₀ A₂₁``:

- If ``a₀₂ : A₀₂ a₀₀ a₀₁``, then ``A₂₂ .trr.1 a₀₂ : A₁₂ (A₂₀ .trr a₀₀) (A₂₁ .trr a₀₁)``.
- If ``a₂₀ : A₂₀ a₀₀ a₁₀``, then ``A₂₂ .trr.2 a₂₀ : A₂₁ (A₀₂ .trr a₀₀) (A₁₂ .trr a₁₀)``.

and so on.  In addition, by instantiating ``A₂₂`` we get a one-dimensional type, which has its own operations.  For instance, given ``a₀₂`` and ``a₂₀`` as above, and also ``a₁₂ : A₁₂ a₁₀ a₁₁``, we have ``A₂₂ a₀₂ a₁₂ .trr a₂₀ : A₂₁ a₀₁ a₁₁``.  As in cubical type theories, when combined with symmetry these "box-filling operations" suffice to construct all the higher groupoid structure of homotopy type theory, including the Martin-Löf eliminatior ``J`` for ``Id`` (with typal computation rule).  A proof of the latter can be found in `test/black/hott.t/J.ny <https://github.com/gwaithimirdain/narya/tree/master/test/black/hott.t/J.ny>`_.

In theory, these operations should all compute based on the type ``A₂`` or ``A₂₂``, making HOTT a fully computational theory.  However, this is not yet fully implemented; currently they compute only for:

- Function types, including :ref:`modal ones<Modal HOTT>`
- Zero-dimensional record types and codatatypes, including higher fields (which in HOTT can only be in a direction of parametricity; see :ref:`Several directions of parametricity`) and :ref:`modal fields<Modal HOTT>`
- Glue types (see below)


Glue types and univalence
^^^^^^^^^^^^^^^^^^^^^^^^^

The second special feature of HOTT is that gel types are replaced by glue types.  Unlike for ``Br Type A B``, it is not possible to define elements of ``Id Type A B`` as explicit record or codata types.  Instead, there is a built-in constant ``glue`` with the following type:

.. code-block:: none

   glue : (A B : Type) (R : A → B → Type)
     (trr : A → B)
     (liftr : (a : A) → R a (trr a))
     (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
     (uliftr : (a : A) (b : B) (r : R a b) → Id (R a) (utrr a b r) r (liftr a))
     (trl : B → A)
     (liftl : (b : B) → R (trl b) b)
     (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
     (uliftl : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
     → Id Type A B

(In a mode theory with several modes, each mode has its own ``glue``, prefixed by the name of the mode: see :ref:`Modal HOTT`.)

That is, ``glue`` is like the ``Gel`` that under parametricity can be defined as a higher-dimensional record type, but it also requires the given correspondence ``R`` to be a *one-to-one-correspondence*: for each ``a : A`` the type of pairs ``(b, r)`` with ``r : R a b`` must be contractible, and likewise for each ``b : B``.  The eight arguments after ``R`` are the components of this, written out as ordinary functions: ``(trr a, liftr a)`` is the center of contraction of the pairs over ``a``, and ``utrr`` and ``uliftr`` contract any other pair ``(b, r)`` onto it; and dually for ``trl``, ``liftl``, ``utrl`` and ``uliftl``.  If we define

.. code-block:: none

   def Σ (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

   def isContr (A : Type) : Type ≔ sig (
     center : A,
     contract : (a : A) → Id A a center )

   def is11 (A B : Type) (R : A → B → Type) : Type ≔ sig (
     contrr : (a : A) → isContr (Σ B (b ↦ R a b)),
     contrl : (b : B) → isContr (Σ A (a ↦ R a b)) )

then a 1-1 correspondence can be glued as follows:

.. code-block:: none

   def glue11 (A B : Type) (R : A → B → Type) (re : is11 A B R) : Id Type A B
     ≔ glue A B R (a ↦ re .contrr a .center .fst) (a ↦ re .contrr a .center .snd)
         (a b r ↦ re .contrr a .contract (b, r) .fst)
         (a b r ↦ re .contrr a .contract (b, r) .snd)
         (b ↦ re .contrl b .center .fst) (b ↦ re .contrl b .center .snd)
         (a b r ↦ re .contrl b .contract (a, r) .fst)
         (a b r ↦ re .contrl b .contract (a, r) .snd)

The built-in ``glue`` simply takes all the components separately so that constants such as ``Σ`` and ``isContr`` don't need to also be built in.

It is possible to prove that any equivalence gives rise to a 1-1 correspondence, and thereby deduce univalence; this can be found in `test/black/hott.t/univalence.ny <https://github.com/gwaithimirdain/narya/tree/master/test/black/hott.t/univalence.ny>`_.  The arguments of ``glue`` are then used to compute the built-in operations such as ``trr`` on ``glue`` types, making univalence computational: for instance, ``glue A B R trr ⋯ .trr a`` computes to ``trr a``.  In higher dimensions, the operations on ``glue`` use the fact that a 1-1 correspondence induces 1-1 correspondences on identity types, which is where the uniqueness arguments ``utrr``, ``uliftr``, ``utrl`` and ``uliftl`` come in.

The syntax of ``glue`` is provisional and may change in the future.  Since it belongs to the type theory, the name ``glue`` can't be redefined, although it can still be used as the name of a field, constructor, or local variable.


Equational reasoning
--------------------

In HOTT mode, elements of ``Id`` are equalities, hence in particular are not just reflexive but also symmetric and transitive.  There is a temporary convenient syntax for equational reasoning with such equalities, which is exemplified as follows:

.. code-block:: none

   def eqreas (A : Type) (x y z w : A) (p : Id A x y) (q : Id A y z) (r : Id A w z)
     : Id A x w ≔ calc
     x
     = y
         by p
     = z
         by q
     = w
         by ← r ∎

An unmarked reason ``by r`` is checked against the forward equality, from the previous term to the next one.  To apply a reason backwards, write ``by ← r`` (or ``by <- r``); Narya then checks ``r`` against the reversed equality.  Since ``←`` is an identifier-constituent, it needs a space afterwards if ``r`` starts with an identifier.

Congruences must be applied explicitly with ``ap``.  If two subsequent terms are definitionally equal, you can omit the ``by`` clause.


HOTT inside parametricity
-------------------------

HOTT can also be encoded in binary observational parametricity by defining a higher coinductive fibrancy predicate:

.. code-block:: none

   option parametric p (rel, Br) ≔ 2

   def isFibrant (A : Type) : Type ≔ codata [
   | x .trr.p : A.0 → A.1
   | x .trl.p : A.1 → A.0
   | x .liftr.p : (a₀ : A.0) → A.2 a₀ (x.2 .trr.1 a₀)
   | x .liftl.p : (a₁ : A.1) → A.2 (x.2 .trl.1 a₁) a₁
   | x .id.p : (a₀ : A.0) (a₁ : A.1) → isFibrant (A.2 a₀ a₁)
   ]

All five methods are 1-dimensional, so their types are defined in a higher-dimensional context consisting of

.. code-block:: none

   A.0 : Type
   A.1 : Type
   A.2 : Br Type A.0 A.1
   x.0 : isFibrant A.0
   x.1 : isFibrant A.1
   x.2 : rel isFibrant A.0 A.1 A.2 x.0 x.1

In other words, the behavior of fibrancy only becomes visible once we have not just one fibrant type, but an equality between fibrant types (including their witnesses of fibrancy).  Given this, the fields ``trr`` and ``trl`` say that we can transport elements back and forth across such an equality, while the fields ``liftr`` and ``liftl`` give "path lifting" operations that "equate" each point to its transported version, heterogeneously along the family ``A``.  Finally, the last field ``id`` says corecursively that the (heterogeneous) identity types of a fibrant type are again fibrant.

The file `test/black/hct-hott.t/fibrant_types.ny <https://github.com/gwaithimirdain/narya/tree/master/test/black/hct-hott.t/fibrant_types.ny>`_ contains proofs that this notion of fibrancy is preserved by most of the standard type constructors (the exceptions being indexed inductive types, which require "fibrant replacement", and the universe, which should be fibrant but this may not be provable internally).  These proofs, in turn, translate into the *definitions* of how the transport and lifting operations should compute on canonical types in the native HOTT mode (although they have to be generalized from, say, W-types to arbitrary inductive types, and so on).
