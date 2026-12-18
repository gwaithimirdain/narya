Parametricity
=============

Narya's support for parametricity builds on the primitives discussed in :ref:`Observational higher dimensions`.  It adds new *directions* of higher-dimensionality to the direction ``e`` of :ref:`Higher Observational Type Theory`, which is always present.  The defining feature of parametricity is then that a higher-dimensional type such as ``A₂ : Id Type A₀ A₁`` is *completely characterized* by its instantiations ``A₂ a₀ a₁``, so that ``Id Type A₀ A₁`` is *equivalent* to the type ``A₀ → A₁ → Type`` of correspondences.  For this reason we usually use a different notation.

Names for parametricity
-----------------------

A direction of parametricity is added by starting a file with an :ref:`option` command of the form

.. code-block:: none

   option parametric LETTER (NAMES) ≔ ARITY

This also chooses the notation for the direction of parametricity, analogous to the primitives ``refl``, ``Id``, and ``ap``, and the superscript letter ``e``, of the HOTT notation that we used in :ref:`Observational higher dimensions`, which remain available for the direction of HOTT.  The ``LETTER``, which is required, must be a single lowercase letter other than ``e``, and is used in generic degeneracies.  The ``NAMES``, which are optional, are a comma-separated list of formally-synonymous prefix names for the basic degeneracy.  The first name, corresponding to ``refl``, is used as the default for 1-dimensional degeneracies.  If there is a second name, corresponding to ``Id``, it is used for 1-dimensional degeneracies of types and type families.  And if there is a third name, corresponding to ``ap``, it is used for 1-dimensional degeneracies of other functions.  If the parenthesized list is omitted, there are no such names, and only generic degeneracies can be used.  The names can't be those of HOTT, or of other directions.  (The name of ``sym`` cannot be changed or removed, and likewise for the digits used in generic degeneracies to indicate permuted dimensions.)

Finally, the ``ARITY``, which is also required, is the number of endpoints of a bridge.  This is usually 2, and we will assume so until :ref:`Varying the arity of parametricity`.  Until then, will assume the command

.. code-block:: none

   option parametric p (rel, Br) ≔ 2

where ``p`` stands for *parametricity*, ``rel`` for *relation* or *relatedness*, and ``Br`` for *bridge* types.  In this notation, we now restate the defining feature of parametricity: a higher-dimensional type such as ``A₂ : Br Type A₀ A₁`` is completely characterized by its instantiations ``A₂ a₀ a₁``, so that ``Br Type A₀ A₁`` is equivalent to the type ``A₀ → A₁ → Type`` of correspondences.

Remember that this command must appear in *every* file of a development that uses parametricity, since files can only import other files that use the same type theory.


Bridge types of the universe
----------------------------

The above principle of parametricity suggests that we should be able to *introduce* elements of ``Br Type A₀ A₁`` by abstraction such as ``x₀ x₁ ↦ …``.  However, if allowed unrestrictedly, this would lead to instantiations of higher-dimensional types *reducing* to syntaxes that cannot be easily recognized as such, which would cause problems for Narya's typechecker.  Therefore, we impose the requirement that the body of such an abstraction must be a *newly declared canonical type* rather than a pre-existing one.  Moreover, the current implementation allows this body to be a *record type* or *codatatype*, but not a *datatype*, and it does not permit other case tree operations in between such as pattern-matching.

We call these *higher-dimensional record types* or *codatatypes*.  Their definition is almost the same as an ordinary record type or codatatype, except that (1) they belong to a (fully instantiated) bridge type of the universe rather than to the universe itself, (2) they must be defined using :ref:`self variable syntax <Self variables for record types>` even in the case of record types, and (3) the self variable becomes a :ref:`cube variable <Cubes of variables>` representing elements of the boundary as well as the "actual" self variable at the top face.

For example, here is the universal 1-dimensional record type, traditionally called ``Gel``:

.. code-block:: none

   def Gel (A B : Type) (R : A → B → Type) : Br Type A B ≔ sig ( a .ungel : R a.0 a.1 )

*(An older alternative syntax* ``sig a b ↦ ( ungel : R a b )`` *is now deprecated.)*

We may allow more flexibility in the future, but in practice the current restrictions do not seem very onerous.  For most applications, the above ``Gel`` record type can simply be defined once and used everywhere, rather than declaring new higher-dimensional types all the time.

In particular, note that because record-types satisfy η-conversion, ``Gel A B R a b`` is definitionally isomorphic to ``R a b``.  Thus, ``Br Type A B`` contains ``A → B → Type`` as a "retract up to definitional isomorphism".  This appears to be sufficient for all applications of internal parametricity.  (``Br Type`` does not itself satisfy any η-conversion rule.)

Like any record type, higher-dimensional records admit :ref:`Let-binding tuple patterns` and :ref:`Matching against tuple patterns`.  For instance, if ``g : Gel⁽ᵉ⁾ (Id A) (Id B) (Id R) a₂ b₂ g₀ g₁``, then ``match g [ (r,) ↦ N ]`` binds ``r : Id R a₂ b₂ (g₀ .ungel) (g₁ .ungel)`` and replaces ``g`` by ``(r,)``.

There is one additional subtlety involving higher-dimensional record and codata types, specifically in their degeneracies.  Since ordinary canonical types are "intrinsically" 0-dimensional, any degeneracy operations on them reduce to a "pure degeneracy" consisting entirely of ``p`` s, e.g. ``M⁽ᵖᵖ⁾⁽²¹⁾`` reduces to simply ``M⁽ᵖᵖ⁾``.  These *pure* degeneracies of canonical types are again canonical types of the same form, as discussed in :ref:`Observational higher dimensions`.

However, an intrinsically higher-dimensional canonical type like ``Gel`` admits some degeneracies that permute the intrinsic dimension with some of the additional dimensions.  The simplest of these degeneracies is ``p1``.  These degeneracies of a higher-dimensional canonical type are *not* any longer canonical; but they are isomorphic to a canonical type by the action of a pure symmetry.

For instance, ``Gel A B R`` is a 1-dimensional type, belonging to ``Br Type A B``.  Thus, we can form the 2-dimensional type ``(Gel A B R)⁽ᵖ¹⁾``, and instantiate it using ``a₂ : Br A a₀ a₁`` and ``b₂ : Br B b₀ b₁`` and ``r₀ : R a₀ b₀`` and ``r₁ : R a₁ b₁`` to get a 0-dimensional type ``(Gel A B R)⁽ᵖ¹⁾ {a₀} {b₀} (r₀,) {a₁} {b₁} (r₁,) a₂ b₂``.  But this type is not canonical, and in particular not a record type; in particular given ``M : (Gel A B R)⁽ᵖ¹⁾ {a₀} {b₀} (r₀,) {a₁} {b₁} (r₁,) a₂ b₂`` we cannot write ``M .ungel``.  However, we have ``sym M : (Gel A B R)⁽¹ᵖ⁾ {a₀} {a₁} a₂ {b₀} {b₁} b₂ (r₀,) (r₁,)``, which doesn't permute the intrinsic dimension ``1`` with the degenerate dimension ``p`` and *is* therefore a record type, and so we can write ``sym M .ungel``, which has type ``Br R a₂ b₂ r₀ r₁``.  In addition, since ``(Gel A B R)⁽ᵖ¹⁾ {a₀} {b₀} (r₀,) {a₁} {b₁} (r₁,) a₂ b₂`` is *isomorphic* to this record type, it also satisfies an eta-rule: two of its terms ``M`` and ``N`` are definitionally equal as soon as ``sym M .ungel`` and ``sym N .ungel`` are.


Varying the arity of parametricity
----------------------------------

The parametricity described above is *binary* in that the bridge type ``Br A x y`` takes *two* elements of ``A`` as arguments.  However, a different "arity" can be specified after the ``≔`` in the ``option parametric`` command.  For instance, with ``option parametric p (rel, Br) ≔ 1`` we have bridge types ``Br A x``, and with ``option parametric p (rel, Br) ≔ 3`` they look like ``Br A x y z``.  Everything else also alters accordingly, e.g. in arity 1 the type ``Br (A → B) f`` is isomorphic to ``{x₀ : A} (x₁ : Br A x) → Br B (f x)``, and a cube variable has pieces numbered with only ``0`` s and ``1`` s.  This also applies to higher-dimensional types, for instance in arity 1 the definition of ``Gel`` is

.. code-block:: none

   def Gel (A : Type) (R : A → Type) : Br Type A ≔ sig ( a .ungel : R a.0 )

Semantically, parametric Narya with arity *n* has a model in the topos of *n*-ary semicartesian cubical sets (or spaces, or objects of some other topos).  Semicartesian cubical sets have faces, degeneracies, and symmetries, but no diagonals or connections, and to say they are *n*-ary means that each 1-cube has *n* "endpoints".  For instance, 1-ary cubes can be thought of as powers of a half-open interval; the category of 1-ary cubes happens to be equivalent to the category of augmented symmetric simplicial sets.

In principle, the arity could be any natural number, but for syntactic reasons Narya currently requires it to be between 0 and 9 inclusive.  The problem with arities greater than 9 is that the syntax ``x.10`` for cube variables would become ambiguous: does ``10`` mean "one-zero" or "ten"?  It would probably be possible to resolve this similarly to how we deal with degeneracies for dimensions above 9, for instance writing ``x..1.0`` for one-zero and ``x..10`` for ten (while keeping the simpler ``x.10`` to mean ``x..1.0``), but this is not a priority because at present we are unaware of any applications of n-ary parametricity for n>2.

Syntactically, nullary parametricity is a bit special because when instantiating a higher-dimensional type there are zero arguments to be supplied, so it is not obvious how to indicate that an instantiation has happened.  To resolve this, each dimension of instantiation that takes zero arguments is indicated by syntactic application to a dot ``.`` that denotes "zero arguments".  Thus, if ``A : Type`` then ``Br A : Type⁽ᵖ⁾ .``, and if ``a : A`` then ``rel a : A⁽ᵖ⁾ .``, while ``rel (rel a) : A⁽ᵖᵖ⁾ . .``, and so on.  Note that each dot must be separated from others by spaces.


Several directions of parametricity
-----------------------------------

The direction ``e`` of :ref:`Higher Observational Type Theory` is always present, and each ``parametric`` setting of the :ref:`option` command adds another direction, with its own letter, names, arity, and (see :ref:`External parametricity`) externality.  There can be any number of them, as long as their letters and names are distinct; for instance

.. code-block:: none

   option parametric p (rel, Br) ≔ 2
   and parametric d (dr) ≔ 1
   and parametric c (cr) ≔ 0

gives, in addition to HOTT's ``refl a : Id A a a``, also ``rel a : Br A a a``, ``dr a : dr A a``, and ``cr a : cr A .``.  The order of the settings doesn't matter.

A higher dimension is now a list of directions, which can be mixed.  Applying a degeneracy outside another adds its direction at the end of the superscript.  For instance, ``refl (rel a) : A⁽ᵖᵉ⁾ (refl a) (refl a) (rel a) (rel a)``, while ``rel (refl a) : A⁽ᵉᵖ⁾ (rel a) (rel a) (refl a) (refl a)``.  These are different types, since a symmetry can permute the positions of a dimension but each position keeps its direction.  Thus ``sym`` relates them: ``sym (refl (rel a)) : A⁽ᵉᵖ⁾ (rel a) (rel a) (refl a) (refl a)``.  Similarly, in a generic degeneracy the letters denote the directions that are degenerated, while the digits denote positions of the dimension of the term it acts on, each with its direction; for instance ``(rel a)⁽ᵉ¹⁾ : A⁽ᵉᵖ⁾ (rel a) (rel a) (refl a) (refl a)``.

A cube variable of a mixed dimension has faces numbered according to the arities of its directions, in the same order as the superscript.  For instance, a variable ``x`` of dimension ``pd`` (where ``p`` has arity 2 and ``d`` arity 1) has faces ``x.00``, ``x.01``, ``x.10``, ``x.11``, ``x.20``, and ``x.21``, of which ``x.21`` is the top one; and a variable of dimension ``ec`` (where ``c`` has arity 0) has faces ``x.00``, ``x.10``, and ``x.20``.

Fibrancy (transport and lifting) is only defined in the direction ``e`` of HOTT.  A type instantiated in another direction, such as ``Br A a₀ a₁``, is fibrant in the direction ``e`` too, so that transport and lifting along ``e`` compute in it, as are types instantiated in several directions.  Narya defines this fibrancy by checking some internal definitions for the directions of the theory.  For the most common theories (no added directions, one internal direction of arity 0 named ``w`` or of arity 1 or 2 named ``p`` in a mode theory with one or two modes, and one external direction of arity 1 named ``d``, as in display type theory, in any discrete two-mode theory that allows it) these are precompiled, but for other theories they are generated and checked at startup, which takes up to a second.  Conversely, :ref:`higher-dimensional record types and codatatypes <Bridge types of the universe>` can be defined only in dimensions that don't involve ``e``, since types in the direction of HOTT must be fibrant; there such types must be defined with ``glue``.
