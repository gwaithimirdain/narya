Modal type theory
=================

Just as type theory can be regarded as a generalization of logic, with types being a generalization of propositions, *modal type theory* is a generalization of modal logic.  Specifically, just as modal logic is enhanced with one or more *modal operators*, which are unary operations on propositions, modal type theory is enhanced with similar unary operations on types.


Mode theories
-------------

The most classical operators in modal logic are "it is necessary that" (traditionally written □) and "it is possible that" (traditionally written ◇), but modern modal logic studies many other operators as well.  Similarly, in modal type theory there are many different kinds of modal operators, with names like "discrete", "codiscrete", "shape", "later", "always", "opposite", "twisted", and others.

Narya implements an extension of `Multimodal Type Theory <https://arxiv.org/abs/2011.15021>`_ (MTT), which is a general framework for describing type theories equipped with modal operators.  MTT is parametrized by a *mode theory*, which specifies not only the modal operators, but also the classes of types they can be applied to and their relationships.

The basic ingredient of a mode theory is a 2-category.  Its objects are called *modes*, and specify the "classes of types" that exist in the theory: each mode has its own separate ordinary type theory.  The morphisms of the mode theory are called *modalities*: each may induce a modal operator that is a functor mapping types of its source mode to types of its target mode.  Finally, the 2-cells of the mode theory specify natural transformations relating the modal operators to each other.  Just as ordinary dependent type theory has semantics in any (∞-)topos, modal type theory has semantics in any *diagram* of (∞-)toposes indexed by its mode 2-category: the functors between such toposes are required to preserve finite limits, but in general nothing more.

Although Narya supports arbitrary mode theories, at present there is no way for the *user* to specify a mode theory directly: all mode theories have to be coded in OCaml and built in to Narya at compile-time.  This limitation will be overcome in the future, but it is tricky because specifying a mode theory involves not only defining a 2-category but also giving *algorithms* for computing with it, specifically for finding 2-cells and testing whether two composites of 2-cells are equal.

Fortunately, AI coding agents are quite good at implementing new mode theories, given a description of the 2-category and using the existing ones as templates.  So if you want a mode theory that Narya doesn't supply yet, just ask, and you may get it quickly.  (Although if your mode theory is complicated, you may need to do some work specifying an algorithm for computing with the 2-cells; AI can't always figure out such an algorithm itself.)

The currently available mode theories are summarized in the :ref:`List of mode theories`, below.  A mode theory is selected by an :ref:`option` command at the beginning of a file such as

.. code-block:: none

   option modal ≔ composable functors

This command can also be given a parenthesized, comma-separated list of clauses that customize the mode theory, as described below.  Like all options, it must appear in *every* file that uses that mode theory; it can be combined with a ``parametric`` setting as in ``option parametric p ≔ 2 and modal ≔ composable functors``.  A file without a ``modal`` setting defaults to the ``trivial`` mode theory, which has one mode and only the identity modality and modal cell.

For illustration purposes, in the rest of this section we will use the following example mode theories:

- ``functor``, which has two modes ``DomType`` and ``CodType`` and a morphism ``○ : DomType → CodType``.
- ``composable functors``, which has three modes ``AType``, ``BType``, and ``CType``, and morphisms ``○ : AType → BType`` and ``▱ : BType → CType``.
- ``adjunction``, which has two modes ``Type`` and ``Disc``, and morphisms ``△ : Disc → Type`` and ``□ : Type → Disc`` that are adjoint, ``△ ⊣ □``.


Modes
^^^^^

In Narya, the name of a mode is the same as the name of the *universe* whose elements are types at that mode.  In particular, the usual universe name ``Type`` is actually the name of the unique mode of the default trivial mode theory (as well as the mode of most single-moded theories).  Each mode theory specifies default names for its modes, as shown in the :ref:`List of mode theories`.  But you can override these defaults with a ``modes`` clause in the ``option modal`` command; this should contain a space-separated list of names to be used in place of *all* the defaults, in the order listed in the table for each mode theory.  For instance:

.. code-block:: none

   option modal ≔ adjunction (modes ≔ Set Space)

Because universes are types, their names inhabit the same name domain as keywords and constant names.  But they are not namespaced, and take precedence over user-defined constants.  For instance, in a mode theory with a mode called ``Type``, you cannot also define a constant named ``Type`` unless you have renamed that mode.

In general, the mode of a compound type or term is deduced automatically from those of its components.  It may occasionally happen that Narya is unable to do this and will report an error; in that case you can add an explicit ascription such as ``: Type`` (this is one rare situation in which you may want to write ``a : A : Type``, although ``a : (A : Type)`` is still easier to read).


Modalities
^^^^^^^^^^

For technical reasons, the underlying category of a mode theory 2-category in Narya is always a *freely generated* category (a 2-category with this property is called *flexible* or *cofibrant*).  This is not a semantically significant restriction, because every 2-category is *equivalent* to one whose underlying 1-category is free (known as its "strictification" or "cofibrant replacement").

Thus, each mode theory specifies a "directed multigraph" or "quiver", whose vertices are the modes and whose edges are *generating modalities*.  General modalities are then free composites of generating ones.  (The identity modality at each mode is, of course, the composite of zero generators.)

Each generating modality has a name, which must be a valid identifier but belongs to a separate name domain from keywords and user constants.  Thus, there can be both a modality named ``♭`` and a constant named ``♭``.  In fact, this sort of "punning" is actually recommended, with the constant ``♭`` being the internalized modal operator (see :ref:`Modal datatypes` and :ref:`Modal records and codata`) induced by the modality ``♭``.  Each mode theory specifies default names for its modalities, shown in the :ref:`List of mode theories`; you can override these with a ``modalities`` clause in the ``option modal`` command, which works like the ``modes`` clause:

.. code-block:: none

   option modal ≔ adjunction (modes ≔ Set Space, modalities ≔ disc pts)

Two generating modalities can have the same name, as long as they have different sources *and* different targets.  For instance, in the ``coreflector functor`` mode theory there are two modes, each of which has a coreflector named (by default) ``♭``.

Renaming modes, modalities, and cells only changes how they are written, so it is local to a file or interactive session.  In particular, one file can import another as long as both use the same mode theory with the same transparency overrides (see :ref:`Windowed matches`), even if they give different names to its modes, modalities, and cells.

Composite modalities are named by a space-separated sequence of generators, in "applicative order": if ``μ`` is a modality from mode ``p`` to mode ``q``, and ``ν`` is a modality from mode ``q`` to mode ``r``, then ``ν μ`` is the composite modality from mode ``p`` to mode ``r``.  In addition, if *all* the modalities in a mode theory have single-unicode-character names (as is the case for the default names of most mode theories), then they can be written without spaces in between, for instance ``△□`` in the coreflection theory.

The primary place that modality names appear in code is as *annotations*, which are written as

.. code-block:: none

   (x :μ| A)

where ``x`` is a variable, or sometimes a term, and ``A`` is a type, or sometimes a placeholder ``_``.  (Modality names can also appear in the names of composite keys; see :ref:`Modal cells`.)

Such annotations appear as the domains of :ref:`Modal function-types`, as the arguments of constructors of :ref:`Modal datatypes`, as discriminees in :ref:`Windowed matches`, as self-variables and projection heads for :ref:`Modal records and codata`, and in :ref:`Modal let-bindings`.  Since modality names are required to be valid identifiers, they are lexed separately from the symbols ``:`` and ``|``, so no spaces are required in ``:μ|`` no matter what the name of ``μ``.  However, if the modality is a composite and not all modality names are single characters, then spaces are required between the generators.

In addition, a mode theory can mark some modalities as having further properties, which will be discussed below in appropriate sections.

* A *tangible* modality can appear in the domain of :ref:`Modal function-types` and the arguments of constructors of :ref:`Modal datatypes`.
* Every modality has a *transparency*, which determines the datatypes for which it can appear as the window in :ref:`Windowed matches`.
* A *sinister* modality must be a left adjoint in the mode theory, and can appear on the self variable of :ref:`Modal records and codata`.
* A *discrete* modality trivializes parametricity on its image; see :ref:`Modal parametric discreteness`.
* A *locker* modality, which must be discrete, guards the application of parametricity; see :ref:`Modally guarded parametricity`.


Modal cells
^^^^^^^^^^^

The 2-cells in the mode theory are also specified by generators.  For instance, in the ``adjunction`` mode theory there are generating cells ``η : 1 ⇒ □△`` and ``ε : △□ ⇒ 1``.  "Horizontal" composites of these 2-cells (that is, composites along 0-cells, i.e. along modes), in applicative order (same order as modality composition) are named by combining them with a dot ``.``, so for instance ``η.η : 1 ⇒ □△□△``.  Horizontal composites with identity cells, a.k.a. "whiskering", are notated by combining generating cells with modality names, so for instance ``□△.η : □△ ⇒ □△□△``.

Accordingly, cell names inhabit the same domain as modality names, and cannot conflict with them; and if all modalities are single characters, cell names cannot be concatenations of modality names.  Two generating cells ``α : μ ⇒ ν`` and ``β : ρ ⇒ σ`` can have the same name as long as neither of their (vertical) targets ``ν`` and ``σ`` factors through the other, that is as long as there does not exist ``τ`` such that ``ν = τ ∘ σ`` or ``σ = τ ∘ ν``.  In particular, this is always allowed if ``ν`` and ``σ`` have different source modes.  For instance, in the ``coreflector functor`` mode theory, the counits ``♭ ⇒ 1`` of both coreflectors are named ``ε``, which is allowed because their target modalities are identities on different modes, while the two directions ``♭○ ⇒ ○♭`` and ``○♭ ⇒ ♭○`` of the isomorphism can be given the same name because neither ``○♭`` nor ``♭○`` factors through the other.  Each mode theory gives names to all its generators; those that are "important" and can be renamed appear in the :ref:`List of mode theories`, and can be renamed with a ``modalcells`` clause in the ``option modal`` command.

There is no syntax for notating "vertical" composites (composites along 1-cells, i.e. along modalities), because the only place that 2-cell names appear in code is as *key* operations on terms, and keying by a vertical composite is the same as keying by each cell individually.  See :ref:`Keys`.

The 2-cells are not *freely* generated by the generators; in most cases they satisfy some equations.  However, those equations are not implemented by any sort of reduction but only when testing for equality.

It is also worth noting that many mode theories are *locally posetal*, meaning that there is at most one 2-cell (up to equality) between any two parallel modalities.  In this case, it is never necessary for the user to refer to 2-cells at all; they are always found automatically when they exist.


Modal contexts
--------------

Using modal type theory requires a bit more attention to "contexts" than using ordinary type theory.  The *context* of a term is what would be displayed above the line if you replace that term by a :ref:`hole <Holes>` and display the hole: it lists all the variables that are in scope at that point.

Locks and annotations
^^^^^^^^^^^^^^^^^^^^^

In modal type theory, every context has a mode, which is the same as the mode of the term being defined in that context (and its type).  MTT additionally extends the notion of context in two ways: locks and annotations.

* If ``μ`` is a modality from mode ``p`` to mode ``q``, then a context at mode ``q`` can be *locked* by ``μ`` to produce a context at mode ``p``.
* Every variable in a context is *annotated* by some modality whose target is the mode of the context.  A variable of type ``A`` annotated by ``μ`` is denoted ``x :μ| A``.  If ``μ`` is a modality from mode ``p`` to mode ``q``, so that the context has mode ``q``, then the type ``A`` has mode ``p``, and is defined in a context consisting of the previous variables that is *locked* by ``μ`` to make it be at mode ``p``.

Semantically, a variable ``x :μ| A`` is equivalent to a variable belonging to ``μ A``, meaning the modal operator associated to ``μ`` applied to ``A``.  But syntactically, modally annotated variables are more primitive, with modal operators being characterized by a universal property that refers to modal variables and context locks.  The semantic meaning of a context lock is a "left adjoint" to the modal operator.

When displaying a context, such as the context of a hole, variable annotations are printed ``x :μ| A`` as above, while each variable that is behind nonidentity locks is shown as locked by the composite of those locks.  Ordinary variables ``x : A`` are simply those annotated by an identity modality.


Keys
^^^^

Annotations and locks interact by way of *key* 2-cells: when a variable in a context is accessed, there must be a key 2-cell from its annotation to the composite of all locks to its right in the context.  (Hence, in particular, those two modalities must have the same source; they always have the some target, namely the mode of the context at the point when the variable was added to it.)

More generally, a key can be applied to any term.  The effect of a key by some 2-cell ``α : μ ⇒ ν`` is that if the context in which that term is being typechecked ends with a lock by ``ν``, then that lock is replaced by a lock by ``μ`` while typechecking the body of the term itself.  This generalizes the previous remark about variables if we take as basic that a variable can always be used when the composite of locks to its right is *exactly* equal to its annotation.

In full generality, the user must specify the 2-cell to use as a key.  The notation for keys is ``#keyname``, applied to a term postfix with the same parsing behavior as a field projection ``.fld``.  Multiple keys in sequence are applied from left to right, like function arguments and fields, and since key action is covariant that means a multiple key like ``#α #β`` indicates the composite of ``α`` first and then ``β``.  Thus, for instance, to key ``x`` by the vertical composite of ``△.η : △ ⇒ △□△`` and ``ε.△ : △□△ ⇒ △``, write ``x #△.η #ε.△`` (which is equal to ``x``, by an adjunction identity).  Note also that since the key need only match the tail end of the locks in the context, this can also be written as ``x #η #ε.△``.

However, often it is not necessary to specify keys explicitly: if Narya can determine that there is a *unique* 2-cell that would work as a key, it will insert it automatically and silently.  Each mode theory supplies an algorithm for finding such unique 2-cells, and often this is all you need.  In particular, many of the supplied mode theories are *locally posetal*, meaning that any two parallel 2-cells are equal, and so *all* extant 2-cells can always be found uniquely.  And even for mode theories that are not locally posetal, in small cases keys are often unique.

By default, Narya also omits unique 2-cell keys when printing a term.  However, the option ``display unique keys ≔ on`` (equivalently, the command-line flag ``-show-unique-keys``, or ``C-c C-d C-k`` in ProofGeneral) instructs it to print (nonidentity) keys even if they are unique.  Identity keys are never printed.


Modal let-only
^^^^^^^^^^^^^^

The :ref:`Let-only binding`, which allows you to synthesize a term in a completely explicit context and then apply a completely explicit substitution (context morphism) to it, generalizes to these new constructs of modal type theory.  You can add locks to the context in which the body is synthesized with the syntax ``and lock □`` interspersed with the let-bound values.  When typechecking the bound terms in this case, the locks in the ambient context must end (at the right) with a matching lock, and that lock is stripped off of the ambient context while typechecking the terms to the left of the ``and lock``.  Moreover, any variables in the context appearing to the right of that lock (or interspersed with it, if the modality is composed of multiple generators) also become inaccessible while checking terms to the left.

You can also add explicit key operations to the substitution with the syntax ``and key α``.  This requires the codomain context (the new one composed of the types in the ``let only``) to end (at the right) with locks matching the source of ``α``, and the domain (ambient) context to end with locks matching the target of ``α``.  In this case, those target locks are stripped off the ambient context and replaced by locks matching the source of ``α`` when typechecking the bound terms to the left of the ``and key``, similarly to the case of ``and lock``.  Semantically, this means *precomposing* the substitution to the left with the key substitution of ``α``.  Note that it does not change the codomain context in which the body is typechecked.  If it appears at the end of the ``let only`` chain, then it is equivalent to acting on the whole result by ``α``, that is ``let only x : A ≔ M and lock μ and key α in N`` is equivalent to ``(let only x : A ≔ M and lock μ in N) #α``.


Modal function-types
--------------------

Since the only :ref:`Built-in types` are universes and functions, in modal type theory we must make both of these modally-aware.  As mentioned in :ref:`Modes`, each mode induces an eponymous universe type.  For functions, we have a *modal function-type* written

.. code-block:: none

   (x :μ| A) → B

In this syntax:

* ``μ`` is a modality (perhaps a generating one or a composite of generators) from some mode ``p`` to some mode ``q``.  To be used this way, the modality ``μ`` must be *tangible*.  (In most mode theories, most or all modalities are tangible.)
* ``A`` is a type at mode ``p``, defined in the current context :ref:`locked <Modal contexts>` by ``μ``.
* ``B`` is a type at mode ``q`` defined in the current context extended by a variable ``x`` of type ``A`` that is :ref:`annotated by <Modal contexts>` ``μ``.

The entire expression ``(x :μ| A) → B`` is then a type at mode ``q``.  And since parameters of a definition are really just function arguments, the same syntax can be used for them:

.. code-block:: none

   def foo (x :μ| A) : B ≔ ...

Elements of the type ``(x :μ| A) → B``, called *modal functions*, are defined by abstraction and used by application, like ordinary functions.  However:

* In an application ``f a`` where ``f : (x :μ| A) → B``, the argument ``a`` is typechecked in the current context locked by ``μ``.
* In an abstraction ``(x ↦ M) : (x :μ| A) → B``, the body ``M`` is typechecked in the current context extended by a variable ``x`` of type ``A`` annotated by ``μ``.  Modally, ascribed abstractions such as ``(x :μ| A) ↦ M`` are also allowed, and synthesize if the body ``M`` synthesizes.

Semantically, a modal function in ``(x :μ| A) → B`` is equivalent to a function ``(x : μ A) → B`` where ``μ A`` denotes application of the modal operator associated to the modality ``μ``.  However, syntactically modal functions are, in a sense, more basic, with the modal operator determined by a universal property using modal functions.

In general, higher-dimensional versions of modal function-types behave like those of ordinary function-types.  For instance, if ``f : (x :μ| A) → B`` then

.. code-block:: none

   refl f : {x₀ :μ| A} {x₁ :μ| A} (x₂ :μ| Id A x₀ x₁) → Id B (f x₀) (f x₁)

For the exception, see :ref:`Discrete modalities`.


Modal datatypes
---------------

The semantic equivalence between ``(x :μ| A) → B`` and ``(x : μ A) → B`` suggests that ``μ A`` is characterized by a positive universal property, making it similar to a :ref:`datatype <Inductive datatypes and matching>`.  Taking this seriously, Narya allows the definition of arbitrary *modal datatypes*, of which positive modal operators are a simple special case.

Modal constructors
^^^^^^^^^^^^^^^^^^

Any argument of any constructor of any datatype can be modally annotated, as with the domain of a modal function.  (As in that case, the modality must be tangible.)  A modal operator is then the particular case of a single-argument single-constructor datatype (which is trivial if not modally annotated).  For instance, the functor operator induced by the modality ``○ : DomType → CodType`` in the ``functor`` mode theory can be defined by

.. code-block:: none

   def ○ (A :○| DomType) : CodType ≔ data [ circ. (x :○| A) ]

Note that the type ``A`` must be a modal variable, so that it can be accessed behind the lock induced by the annotation in the argument.

The constructor ``circ.`` then behaves like a modal function ``(x :○| A) → ○ A``.  And we can match against an element of ``○ A``, obtaining a modal variable:

.. code-block:: none

  def foo (A :○| DomType) (u : ○ A) : B ≔ match u [ circ. x ↦ ? ]
  
Here in the hole we have a variable ``x :○| A``.  This says essentially that ``circ. : (x :○| A) → ○ A`` is the "universal modal function" with its domain.

In general, higher-dimensional versions of modal datatypes behave like those of ordinary datatypes.  For instance, we have

.. code-block:: none

   Id ○ : {A₀ :○| DomType} {A₁ :○| DomType} (A₂ :○| Id DomType A₀ A₁)
            →⁽ᵉ⁾ Id CodType (○ A₀) (○ A₁)

and ``Id ○ A₂`` behaves like an indexed datatype ``○ A₀ → ○ A₁ → CodType`` with a single constructor

.. code-block:: none

   circ. {x₀ :○| A₀} {x₁ :○| A₁} (x₂ :○| A₂ x₀ x₁) : Id ○ A₂ (circ. x₀) (circ. x₁)

For the exception, see :ref:`Discrete modalities`.


Windowed matches
^^^^^^^^^^^^^^^^

Ordinary matches on modal datatypes, however, are insufficient in general to prove basic facts like the functoriality of modal operators.  For instance, in the ``composable functors`` mode theory, with modalities ``○ : AType → BType`` and ``▱ : BType → CType``, if we define modal operators for both generating modalities and their composite:

.. code-block:: none

   def ○ (X :○| AType) : BType ≔ data [ circ. (_ :○| X) ]

   def ▱ (Y :▱| BType) : CType ≔ data [ par. (_ :▱| Y) ]

   def ▱○ (X :▱○| AType) : CType ≔ data [ parcirc. (_ :▱○| X) ]

then we can define a transformation from ``▱○ X`` to ``▱ (○ X)``:

.. code-block:: none

   def colax (X :▱○| AType) (u : ▱○ X) : ▱ (○ X) ≔ match u [
   | parcirc. x ↦ par. (circ. x)]

but attempting to define a transformation the other way runs into a problem.  We start with the obvious

.. code-block:: none

   def lax (X :▱○| AType) (u : ▱ (○ X)) : ▱○ X ≔ match u [
   | par. y ↦ ? ]

We would now like to match on ``y``, destructing it into ``circ. x``, and return ``parcirc. x``.  But in the hole context we have ``y :▱| ○ X``, and in fact ``y`` doesn't even live at the mode ``CType`` where we are working, so it seems that an ordinary ``match y`` would be impossible.

In MTT this problem is solved by *window modalities*.  The discriminee of a match can be annotated by a modality, called a "window modality".  In this case it is checked or synthesized in a context locked by that window modality, and the window modality is composed with any annotations on the pattern variables in the branches of the resulting match (to put them at the correct mode).

In particular, in the above case we can write

.. code-block:: none

   def lax (X :▱○| AType) (u : ▱ (○ X)) : ▱○ X ≔ match u [
   | par. y ↦ match (y :▱| _) [ circ. x ↦ ? ]]

The placeholder ``_`` stands for the datatype that ``y`` belongs to, which can be used instead if desired:

.. code-block:: none

   def lax (X :▱○| AType) (u : ▱ (○ X)) : ▱○ X ≔ match u [
   | par. y ↦ match (y :▱| ○ X) [ circ. x ↦ ? ]]

Now in the hole we have ``x :▱○| X``, annotated by the composite modality ``▱○``, so we can fill the hole with ``parcirc. x`` as desired.

.. code-block:: none

   def lax (X :▱○| AType) (u : ▱ (○ X)) : ▱○ X ≔ match u [
   | par. y ↦ match (y :▱| _) [ circ. x ↦ parcirc. x ]]

In general, the correct window modality for a match cannot be deduced automatically, and must be supplied by the user with an annotation of this sort.  However, there is one case in which a window modality is inferred automatically: if the term being matched against is a free variable with a modal annotation on it, and no window modality is supplied explicitly, then the window defaults to the variable's annotation modality.  This is the case in the example of ``lax`` above, so we actually *can* also write

.. code-block:: none

   def lax (X :▱○| AType) (u : ▱ (○ X)) : ▱○ X ≔ match u [
   | par. y ↦ match y [ circ. x ↦ parcirc. x ]]

but it's important to realize that the window modality is implicitly present even in this case.  In addition, even for a variable this is not always the *correct* choice: you might want to use a different window modality that's related to the variable's annotation by a key, in which case the window needs to be given explicitly.

In a multiple or deep match, a discriminee with a window modality can also be matched against a variable pattern, as in ``match (y :▱| _) [ z ↦ M ]``.  This doesn't match against anything, so it places no requirements on the window modality (see below); instead it let-binds ``z`` modally to the discriminee, as in ``let z :▱| _ ≔ y in M`` (see :ref:`Modal let-bindings`).

In principle, a window modality can be applied to *any* match: the datatype doesn't have to have any modal constructors itself.  However, this has consequences for the semantics of the window modality: it necessarily "preserves" all datatypes that it can be a window for.  Since this may be undesired, each modality has a *transparency* governing its applicability as a window.  (This is unrelated to the similarly-named :ref:`attributes of record types <Eta-expansion and opacity>`.)  There are five possible transparencies, each permitting everything that the previous ones do:

* ``none``: The modality cannot be a window for any match.

* ``singleton``: The modality can be a window for a match on any *non-recursive single-constructor* datatype.  This is the minimum necessary to ensure we can prove functoriality of modal operators, as above.  All the modalities in the standard mode theories have at least this transparency (though some in :ref:`discrete mode theories <Modal parametric discreteness>` do not).

* ``nonrecursive``: The modality can be a window for a match on any *non-recursive* datatype, including those with zero constructors.  This means that the modal operator preserves finite colimits (or, at least, finite coproducts, including the initial object; other finite colimits must wait for :ref:`Higher inductive types`).  Since left adjoints preserve colimits, all the left adjoints in the standard mode theories have at least this transparency, such as ``△`` in most theories that have it.  This is also the minimum transparency required of the modality annotating a pattern variable of empty type in order for it to refute an omitted branch of a match.

* ``finitary``: The modality can be a window for a match on any non-recursive datatype, and also on a recursive one all of whose recursive occurrences are *direct*, meaning that the type of some constructor argument is exactly an instance of the datatype (or family of datatypes, possibly mutual) being defined.  Thus each constructor has some fixed finite number of recursive arguments.  For instance, the natural numbers ``data [ zero. | suc. (_ : ℕ) ]`` are allowed, as are lists and binary trees, but a W-type ``data [ sup. (a : A) (f : B a → W) ]`` is not, since the argument ``f`` is not direct, consisting of a whole ``B a``-indexed family of recursive arguments.  Similarly, an occurrence of the datatype as an argument of some other type family, or in an index, is not direct.  No modality in the standard mode theories has this transparency by default.  However, inverse images of geometric morphisms do preserve initial algebras of finitary algebraic theories, including the natural numbers object, so it is sensible to give this transparency to any left adjoint modality with that intended semantics.

* ``any``: The modality can be a window for any match at all.  This is a very strong property: it implies that the modal operator preserves all recursive datatypes.  The only nonidentity modality in the standard mode theories with this transparency by default is ``△`` in ``tconn``; this is semantically justified because it is the inverse image of a locally connected geometric morphism, so it preserves both colimits and function-types, out of which inductive types are constructed (at least in Grothendieck topoi) by transfinite iteration.  (Some additional modalities have this transparency in :ref:`discrete mode theories <Modal parametric discreteness>`.)

A datatype is *recursive* if it refers to itself through the constructor argument types of datatypes being defined at the same time, i.e. in the same mutual ``def`` block or ``let rec`` block (or inside one of its own constructor argument types).  Thus in

.. code-block:: none

   def X : Type ≔ data [ x. (_ : Y) ]
   and Y : Type ≔ data [ y. ]

neither ``X`` nor ``Y`` is recursive, since ``Y`` does not refer back to ``X``; but if it did, they would both be recursive, with all their recursive occurrences direct.  A datatype can also refer to itself through some other definition in the same block that is not a datatype, as in ``def F : Type ≔ D → D and D : Type ≔ data [ d. (_ : F) ]``; such an occurrence is indirect, unless the other definition (or each branch of its case tree) is exactly an instance of the datatype, as in ``def F : Type ≔ D``.  Whether something is an instance is determined syntactically, apart from looking through ``let``-bound variables, rather than by unfolding definitions: in ``def G (A : Type) : Type ≔ A and D : Type ≔ data [ d. (_ : G D) ]`` the occurrence of ``D`` is indirect, although ``G D`` computes to ``D``.  A type family defined by a case tree whose branches are different datatypes is analyzed one branch at a time: an occurrence that computes to one particular branch refers only to that branch's datatype.  Thus in

.. code-block:: none

   def T (b : Bool) : Type ≔ match b [
   | true. ↦ data [ t. (_ : T false.) ]
   | false. ↦ data [ f. ] ]

neither ``T true.`` nor ``T false.`` is recursive; but an occurrence such as ``T x`` with ``x`` a variable, which doesn't compute to a datatype, counts as referring to all the branches.  An occurrence of a datatype defined by an earlier command, or by a ``let rec`` that has already ended, is not recursive at all.

A datatype with an unsolved :ref:`hole<Holes>` in its constructor types might turn out to be recursive, so until that hole is solved it can only be matched on under a window with transparency ``any``.  Once the hole is solved, its solution is analyzed like any other definition: if the solution is exactly an instance of the datatype, the hole counts as a direct occurrence, and otherwise any occurrence in it is indirect.

Each mode theory specifies a default transparency for each of its *generating* modalities, but you can override any of these with a ``transparent`` clause in the ``option modal`` command.  For instance,

.. code-block:: none

   option modal ≔ functor (transparent ○ ≔ nonrecursive)

makes the modality ``○`` in the ``functor`` mode theory preserve non-recursive datatypes.  There can be one such clause for each generating modality, as in

.. code-block:: none

   option modal ≔ adjunction (transparent △ ≔ any, transparent □ ≔ nonrecursive)

If you also rename the modalities, the ``transparent`` clauses must use the new names.  If several generating modalities have the same name, a ``transparent`` clause for that name applies to all of them.  To specify the transparency of only one of them, qualify it by its source and target modes, as in

.. code-block:: none

   option modal ≔ coreflector functor (transparent (♭ : DomType → DomType) ≔ nonrecursive)

If you also rename the modes, the qualified name must use their new names.  No modality can be given more than one transparency, so a name can't have both a qualified and an unqualified clause.

It is up to you to ensure that the transparencies you choose are justified by the semantics you have in mind.

The transparency of a composite modality is the smallest transparency of its factors, after first simplifying it according to the isomorphisms in the mode theory.  For instance, in ``spatial`` we have ``♭♯ ≅ ♭``, so ``♭♯`` has the same transparency as ``♭``.  The identity modality can always be a window for any match.

A modality with transparency at least ``singleton`` can also be a window for *indexed* single-constructor non-recursive datatypes, which in particular means it preserves the Martin-Löf identity type, and therefore preserves finite limits internally.  However, even a modality with transparency ``none`` preserves finite products, and in the standard categorical semantics it must preserve at least pullbacks of display maps.  Moreover, when :ref:`Higher Observational Type Theory` is on, all modal operators preserve the observational identity types; this follows from the remarks above about higher-dimensional versions of modal datatypes.  Thus, one should really think of *all* modal operators as semantically corresponding to *finite-limit-preserving* functors.  (This is particularly convenient for applications to topos theory, in which a geometric morphism is an adjoint pair of finite-limit-preserving functors.)

Since record types satisfy η-conversion, *any* modality can be a window when :ref:`Matching against tuple patterns`.  As usual, of course all the pattern variables inherit the window as an annotation.


Modal records and codata
------------------------

The "positive" modal operators obtained as a special case of modal datatypes are the only ones present in the original theory MTT.  Narya also implements an enhancement called `Multimodal Adjoint Type Theory <https://entics.episciences.org/paper/view/id/12300>`_ (MATT), based on an earlier type theory called FitchTT from `Modalities and Parametric Adjoints <https://dl.acm.org/doi/10.1145/3514241>`_.  FitchTT and MATT add "negative" modal operators to MTT, and in Narya these are a special case of *modal records and codatatypes*.

Dually to modal constructors of datatypes, any record or codatatype can have *modal fields*.  And just as a modal constructor can be viewed as a modal function, so can a modal field.  But now since the domain of a field-qua-function is the record/codata type itself, that is what gets modally annotated.

For technical reasons, the modality which is used in such an annotation is required to have a right adjoint (that is, to be a left adjoint) in the mode 2-category.  Each mode theory can mark some of its modalities as *sinister* by supplying a right adjoint to them; they can then annotate modal fields.  All left adjoints in the standard mode theories are sinister.

The simplest sort of modal codatatype has one field that is modally annotated.  For instance, in the mode theory ``adjunction`` the modality ``△ : Disc → Type`` is sinister, with right adjoint ``□ : Type → Disc``, and so we can define:

.. code-block:: none

   def □ (A :□| Type) : Disc ≔ codata [
   | (x :△| _) .unbox : A ]

The placeholder ``_`` stands for the codatatype being defined, which can be used instead if desired:

.. code-block:: none

   def □ (A :□| Type) : Disc ≔ codata [
   | (x :△| □ A) .unbox : A ]

Note that the ``△``-annotation appears on the self-variable ``x`` to which the field ``.unbox`` is applied.  We have named the modal operator ``□``, the right adjoint of ``△``, because it goes in that direction, and indeed is equivalent to the positive modal operator associated to ``□``.  Thus, the modal operators that can be defined negatively are the right adjoints (whose left adjoints are sinister).

Note also that ``A`` itself is ``□``-annotated and lives at the mode ``Type``, the domain of ``□``.  In general, the type of a modal field is typechecked in a context locked by the *right adjoint*, which in the above case is ``□`` so that we can use the ``□``-annotated variable ``A``.  More precisely, that context is the ambient one locked by the right adjoint and *then* extended by the self-variable, which is annotated by the left adjoint; thus in the above example the context of ``A``, the type of ``.unbox``, is

.. code-block:: none

   A :□| Type (locked: □)
   x :△| □ A

The self-variable can therefore be used in the field's type (and in the types of later fields) whenever there is a key from the left adjoint to the composite of the locks to its right, just as for any other variable.  (This is equivalent to the more naive-looking alternative of extending by an identity-annotated self-variable and then locking by the right adjoint, since the required keys ``f ⇒ ν`` and ``1 ⇒ g ν`` are interderivable using the unit and counit of the adjunction; but the above is the presentation used by Multimodal Adjoint Type Theory.)

A modal :ref:`higher field <Higher coinductive types>` works the same way, except that the context is first degenerated by the field's intrinsic dimension, so that the self-variable is a cube of that dimension.  For instance:

.. code-block:: none

   option parametric p (rel, Br) ≔ 2
   and modal ≔ spatial

   def √♭ (B :♯| Type) : Type ≔ codata [ (x :♭| _) .root.p : ? ]

    ￫ info[I3003]
    ￮ hole ?0:

      B.0 :♯| Type (locked: ♯)
      B.1 :♯| Type (locked: ♯)
      B.2 :♯| Type⁽ᵖ⁾ B.0 B.1 (locked: ♯)
      x.0 :♭| √♭ B.0
      x.1 :♭| √♭ B.1
      x.2 :♭| √♭⁽ᵖ⁾ B.2 x.0 x.1

Similarly, when defining an element of a modal codatatype by comatching, the value corresponding to a modal field is typechecked in a context locked by the right adjoint:

.. code-block:: none

   def box (A :□| Type) (a :□| A) : □ A ≔ [
   | .unbox ↦ a ]

When *projecting* a modal field from an element of a modal datatype, however, the element is typechecked in a context locked by the *left* adjoint.  Unfortunately, Narya can't infer this modality from the field name, because the same field name could be used by many different codatatypes with different modal annotations: the only way to find the correct codatatype is to synthesize a type for the element being projected, but that can't be done until we already have the modality to lock the context to synthesize it in!  Therefore, in general the element being projected must be explicitly annotated with that left adjoint modality, mirroring the self variable in the codata definition.

.. code-block:: none

   def unbox (A :△□| Type) (u :△| □ A) : A ≔ (u :△| _) .unbox

Once again, you can also write ``(u :△| □ A) .unbox`` if desired.

However, if the element being projected is a variable or a constant (possibly with keys applied), Narya can find its type without synthesizing it under a lock, so in this case the annotation can be omitted and is inferred from the field:

.. code-block:: none

   def unbox (A :△□| Type) (u :△| □ A) : A ≔ u .unbox

The inferred annotation is used exactly as if you had written it, so for instance the variable must still be usable behind a lock by the left adjoint (with a unique key, if necessary).

A record with modal fields also admits :ref:`Matching against tuple patterns`.  In this case the new free variables in a tuple match corresponding to modal fields are annotated by the right adjoint of the field's adjunction, composed with any window modality.

The unit and counit of the adjunction ``△ ⊣ □`` are used in the reduction and equality-checking rules.  For instance, with the above definitions, in context of ``A :△□| Type`` and ``a :△□| A`` we can write ``unbox A (box A a)``, which then reduces to ``a`` but with the counit cell ``△□ ⇒ 1`` applied as a key.

The unit cell isn't used for modal codatatypes, but it is used for modal record types which have an η-conversion rule.  To have modal fields, a record must be defined using :ref:`self variables <Self variables for record types>`:

.. code-block:: none

   def □′ (A :□| Type) : Disc ≔ sig (
     (x :△| _) .unbox : A)

Then we can define

.. code-block:: none

   def box_unbox (A :□| Type) (u : □′ A) : □′ A ≔
     (unbox ≔ (u :△| _) .unbox)

This doesn't reduce, but it should be equal to ``u`` by η-conversion.  However, to test records for η-equality we need to project out all their fields, and in order to write ``(box_unbox A u :△| _) .unbox`` and ``(u :△| _) .unbox`` we need them to be defined in a ``△``-locked context.  Thus, internally Narya applies the unit ``1 ⇒ □△`` as a key first, obtaining both ``box_unbox A u`` and ``u`` in a context locked by ``□△``, then projects out the ``.unbox`` field and compares the results for equality in the remaining ``□``-locked context.  (As a user you shouldn't often need to be aware of this, but we mention it to justify the requirement of a full adjunction.)

In general, higher-dimensional versions of modal records and codata behave like those of ordinary records and codata.  For instance, we have

.. code-block:: none

   Id □′ : {A₀ :□| Type} {A₁ :□| Type} (A₂ :□| Id Type A₀ A₁) → Id Disc (□′ A₀) (□′ A₁)

and ``Id □′ A₂`` behaves like a record type with a single field

.. code-block:: none

   (u :△| Id □′ A₂ u₀ u₁) .unbox : A₂ ((u₀ :△| □′ A₀) .unbox) ((u₁ :△| □′ A₁) .unbox)

As before, for the exception see :ref:`Discrete modalities`.


Modal let-bindings
------------------

The variable in a non-recursive let-binding can also be annotated with a modality, as in

.. code-block:: none

   let x :□| A ≔ M in N

As with an ordinary let-binding, this is similar to writing a function redex

.. code-block:: none

   ((x :□| A) ↦ N) M

In particular, therefore, the type ``A`` and the value ``M`` are typechecked in a ``□``-locked context, while the body ``N`` is checked (or synthesized) in a context extended by an annotated variable ``x :□| A``.  And also as in the non-modal case, the difference between a let-binding and a function redex is that ``x`` is bound to the *value* ``M``, not just the type ``A``, already when *checking* the body ``N``.

Unlike in the non-modal case, the type ``A`` cannot be omitted entirely, because the syntax for the modal annotation (such as ``:□|``) requires it.  However, if ``M`` synthesizes (in the locked context), the type can be written as a placeholder, as in ``let x :□| _ ≔ M in N``.

If a let-bound function has parameters, then each of those can have a modality, as in ``let f (x :□| A) (y : B) : C ≔ M in N``, just like the parameters of a ``def``.  However, if a let-binding has a modality on the variable being bound, then it cannot use parameter syntax, as then the modal annotation would confusingly look like it applied to the output type only.  To bind a function modally, write its arguments in its type instead, as in ``let f :□| (x : A) → B ≔ x ↦ M in N``.

Recursive let-bindings can not currently be modal.

However, :ref:`Let-binding tuple patterns` can have a modality.  If in addition the record type has :ref:`modal fields<Modal records and codata>`, the variable for such a field is bound, like the corresponding component of a tuple, behind a lock by the right adjoint of the field's adjunction: its modality is that of the let-binding composed with that right adjoint, and its value is the projection of ``M`` with the left adjoint, such as ``(M :♭| _) .fld``.


Modal binding notations
-----------------------

When using :ref:`Binding notations`, the variable can be modally ascribed to produce a modal abstraction.  For instance, with

.. code-block:: none

   notation(1) "∃" x "," P ≔ exists (x ↦ P)

writing ``∃ (x :□| A), P x`` translates to ``exists ((x :□| A) ↦ P x)`` (which might or might not typecheck).

On the other hand, the variable in a typed binder can be given a modal annotation when the notation is defined:

.. code-block:: none

   notation(1) (x :□| A) "⊗" B ≔ Σ A (x ↦ B)

This must then match the modality of the function-type argument of the head, and must also be given explicitly and identically whenever the notation is used, as in ``(x :□| A) ⊗ B x``.  As usual, the lack of any annotation is equivalent to annotating by the identity modality.  This includes the non-dependent version, so with the above notation you have to write ``(_ :□| A) ⊗ B`` rather than ``A ⊗ B``, just as a non-dependent modal function-type must be written ``(_ :□| A) → B``.

If the head is a constructor, then there is no particular function-type for the modality to match, since the same constructor name can be used in many datatypes, perhaps at different modes.  Thus, a typed binder for a constructor can't be annotated by a specific modality.  If it is not annotated, then the notation can be used only with identity modalities (at any mode).  Alternatively, it can be annotated by a placeholder:

.. code-block:: none

   notation(1) (x :_| A) "⊗" B ≔ sup. A (x ↦ B)

This notation can be used with any modality, at any mode.  The modality must still be given explicitly whenever the notation is used (unless it is the identity), as in ``(x :□| A) ⊗ B x``, and must match the type of the argument in the datatype that this ``sup.`` belongs to.  When printing terms, a notation without an annotation is used only if the modality is an identity, while one with a placeholder is always used.  (A placeholder is not allowed when the head is a constant, since then the notation can only be used with the modality that appears in the type of that constant.)


Modal HOTT
----------

The interaction of modal features with :ref:`Higher Observational Type Theory` is not yet fully implemented.  The HOTT primitives work for types not involving modal features, and for function types with a modal domain, such as ``(x :□| A) → B x``.

Transport and lifting in a modal function type are computed as for an ordinary one: to transport a function forwards, we transport its argument backwards in the domain, at the mode where that lives, and then its value forwards in the codomain.  For instance, if ``A₂ : Id Type A₀ A₁`` and ``f : (x :□| A₀) → B``, then ``refl ((X ↦ (x :□| X) → B) : (X :□| Type) → Disc) A₂ .trr f`` is equal to ``a₁ ↦ refl B .trr (f (A₂ .trl a₁))``.

In a mode theory with several modes, the HOTT primitives work at each of them.  Types at every mode have transport and lifting, and each mode has its own ``glue``, for its own universe.  These are prefixed by the mode's name, as in ``Type.glue`` and ``Disc.glue : (A B : Disc) (R : A → B → Disc) ⋯ → Id Disc A B``, and if the mode is renamed with a ``modes`` clause, the prefix follows the renaming.  (In a mode theory with only one mode, it is just ``glue``.)


List of mode theories
---------------------

We organize the mode theories into groups to make them easier to look up.  The default names for the modes, modalities, and 2-cells shown in the table can be overridden by ``modes``, ``modalities``, and ``modalcells`` clauses in the ``option modal`` command, as described above.  Some mode theories also have "discrete" versions, selected by a ``discrete`` clause and discussed under :ref:`Modal parametric discreteness`.

The unicode characters used as mode names can be obtained with the following backslash commands in the Agda and TeX input-modes for Emacs.  Remember that you can also rename them with a ``modalities`` clause.

.. csv-table:: Mode names
   :widths: auto
   :header-rows: 1
   :stub-columns: 1

   "Character", "Agda input-mode", "TeX input-mode"
   "``♭``", "``\flat``", "``\flat``"
   "``♯``", "``\sharp``", "``\sharp``"
   "``♮``", "``\natural``", "``\natural``"
   "``△``", "``\T6``", "``\bigtriangleup``"
   "``□``", "``\sq``", "``\square`` or ``\Box``"
   "``◇``", "``\di2``", "``\Diamond``"
   "``∇``", "``\nabla``", "``\nabla``"
   "``○``", "``\ci2``", "--"


Testing mode theories
^^^^^^^^^^^^^^^^^^^^^

These mode theories are very simple, intended mainly for testing features.  They are all locally posetal.  In each case we list the modes, the generating modalities, and the generating 2-cells.

.. csv-table:: Testing mode theories
   :widths: auto
   :header-rows: 1
   :stub-columns: 1

   "Name", "Modes", "Modalities", "2-cells"
   "``functor``", "| ``DomType``,
   | ``CodType``", "``○ : DomType → CodType``", "--"
   "``composable functors``", "| ``AType``,
   | ``BType``,
   | ``CType``", "| ``○ : AType → BType``,
   | ``▱ : BType → CType``", "--"
   "``transformation``", "| ``DomType``,
   | ``CodType``", "| ``○ : DomType → CodType``,
   | ``▱ : DomType → CodType``", "| ``α : ○ ⇒ ▱``"
   "``composable transformations``", "| ``DomType``,
   | ``CodType``", "| ``○ : DomType → CodType``,
   | ``▱ : DomType → CodType``,
   | ``▹ : DomType → CodType``", "| ``α : ○ ⇒ ▱``,
   | ``β : ▱ ⇒ ▹``,
   | ``βα : ○ ⇒ ▹``"
   "``interchange``", "| ``AType``,
   | ``BType``,
   | ``CType``", "| ``▹, ◃ : AType → BType``,
   | ``▸, ◂ : BType → CType``", "| ``α : ▹ ⇒ ◃``,
   | ``β : ▸ ⇒ ◂``"


Single-mode theories
^^^^^^^^^^^^^^^^^^^^

These mode theories all have only one mode ``Type``.  We do not list all the generating 2-cells, but only some of the most important ones and some of their consequences.  For non-locally-posetal theories, we give the names of all the generators that can be renamed, in order, followed by other cells that exist.

.. csv-table:: Single-mode theories
   :widths: auto
   :header-rows: 1
   :stub-columns: 1

   "Name", "Modalities", "2-cells", "Locally Posetal"
   "| ``coreflector``,
   | a.k.a. ``crisp``", "``♭ : Type → Type``", "| ``♭♭ ≅ ♭``, ``♭ ⇒ 1``", "yes"
   "``reflector``", "``♯ : Type → Type``", "| ``♯♯ ≅ ♯``, ``1 ⇒ ♯``", "yes"
   "``comonad``", "``♭ : Type → Type``", "| ``ε : ♭ ⇒ 1``, ``δ : ♭ ⇒ ♭♭``", "no"
   "``monad``", "``♯ : Type → Type``", "| ``η : 1 ⇒ ♯``, ``μ : ♯♯ ⇒ ♯``", "no"
   "``comonad with coreflector``", "| ``♭ : Type → Type``
   | ``□ : Type → Type``", "| ``ε□ : □ ⇒ 1``, ``δ□ : □ ⇒ □□``,
   | ``♭♭ ≅ ♭``, ``♭ ⇒ 1``", "no"
   "``spatial``", "| ``♭ : Type → Type``
   | ``♯ : Type → Type``", "| ``♭♭ ≅ ♭``, ``♭ ⇒ 1``,
   | ``♯♯ ≅ ♯``, ``1 ⇒ ♯``,
   | ``♯♭ ≅ ♯``, ``♭♯ ≅ ♭``", "yes"
   "``cospatial``", "| ``ʃ : Type → Type``
   | ``♭ : Type → Type``", "| ``ʃʃ ≅ ʃ``, ``1 ⇒ ʃ``,
   | ``♭♭ ≅ ♭``, ``♭ ⇒ 1``,
   | ``ʃ♭ ≅ ♭``, ``♭ʃ ≅ ʃ``", "yes"
   "``ambiflector``", "``♮ : Type → Type``", "| ``ø : 1 ⇒ 1``,
   | ``♮ ⊣ ♮``, ``♮♮ ≅ ♮``,
   | ``1 ⇒ ♮``, ``♮ ⇒ 1``,
   | ``♮♮ ≅ ♮``, ``♮ ⊣ ♮``", "no"

On the names for these theories that may not be self-explanatory:

* ``spatial`` type theory was so-called in the paper `Brouwer's fixed-point theorem in real-cohesive homotopy type theory <https://arxiv.org/abs/1509.07584>`_ because its intended models were toposes of spaces, with ``♭`` assigning the discrete topology and ``♯`` the codiscrete one, and ``♭ ⊣ ♯``.
* ``cospatial`` is the dual of ``spatial``, with ``ʃ ⊣ ♭`` instead.
* ``crisp`` type theory was so-called in the paper `Internal Universes in Models of Homotopy Type Theory <https://arxiv.org/abs/1801.07664>`_ because its ``♭``-annotated variables (see below) were called "crisp" variables (taken from the previous paper).
* ``comonad with coreflector`` has both a coreflector ``♭`` and a non-idempotent comonad ``□``, with no relation between them.  Each cell is determined by what it does to the ``□`` strands, so only the cells of ``□`` can be renamed.
* ``ambiflector`` is a single functor that is both a reflector and a coreflector, adjoint to itself, as used in the paper `Synthetic Spectra via a Monadic and Comonadic Modality <https://arxiv.org/abs/2102.04099>`_.


Multi-mode theories
^^^^^^^^^^^^^^^^^^^

These mode theories have more than one mode, so we list the modes, as well as the generating modalities and important/renameable 2-cells.  Many of these have one of the above single-mode theories as a sub-theory at the mode ``Type``, for instance ``♭ = △□`` embeds ``coreflector`` into ``coreflection`` and so on.  The common mode name ``Disc`` reflects the feature of many models in which types at that mode have "discrete" topological or higher structure; one instance of this that can be turned on in Narya is Parametrically :ref:`Discrete modalities`.

.. csv-table:: Multi-mode theories
   :widths: auto
   :header-rows: 1
   :stub-columns: 1

   "Name", "Modes", "Modalities", "2-cells", "l.p."
   "``adjunction``", "``Disc``, ``Type``", "| ``△ : Disc → Type``,
   | ``□ : Type → Disc``", "| ``η : 1 ⇒ □△``, ``ε : △□ ⇒ 1``
   | ``△ ⊣ □``", "no"
   "``coreflection``", "``Disc``, ``Type``", "| ``△ : Disc → Type``,
   | ``□ : Type → Disc``", "| ``△□ ⇒ 1``, ``□△ ≅ 1``
   | ``△ ⊣ □``", "yes"
   "``left factored coreflection``", "| ``DomType``,
   | ``CodType``,
   | ``Disc``", "| ``□ : CodType → Disc``,
   | ``△ : Disc → DomType``,
   | ``○ : DomType → CodType``", "| ``○△□ ⇒ 1``, ``□○△ ≅ 1``
   | ``○△ ⊣ □``", "yes"
   "``coreflector functor``", "| ``DomType``,
   | ``CodType``", "| ``♭ : DomType → DomType``,
   | ``♭ : CodType → CodType``,
   | ``○ : DomType → CodType``", "| ``ε : ♭ ⇒ 1``, ``Δ : ♭ ⇒ ♭♭`` (at each mode),
   | ``α : ♭○ ⇒ ○♭``, ``α⁻¹ : ○♭ ⇒ ♭○``", "yes"
   "``local``", "``Disc``, ``Type``", "| ``△ : Disc → Type``,
   | ``□ : Type → Disc``
   | ``∇ : Disc → Type``", "| ``△ ⊣ □ ⊣ ∇``,
   | ``△□ ⇒ 1``, ``1 ≅ □△``,
   | ``1 ⇒ ∇□``, ``□∇ ≅ 1``", "yes"
   "``tconn``", "``Disc``, ``Type``", "| ``◇ : Type → Disc``,
   | ``△ : Disc → Type``,
   | ``□ : Type → Disc``", "| ``◇ ⊣ △ ⊣ □``,
   | ``△□ ⇒ 1``, ``1 ≅ □△``,
   | ``1 ⇒ △◇``, ``◇△ ≅ 1``", "yes"
   "``gwpt``", "``Disc``, ``Type``", "| ``△ : Disc → Type``,
   | ``□ : Type → Disc``,
   | ``◇ : Type → Disc``,
   | ``∇ : Disc → Type``", "| ``1⇨□△ : 1 ⇒ □△``,
   | ``△□⇨1 : △□ ⇒ 1``,
   | ``1⇨∇◇ : 1 ⇒ ∇◇``,
   | ``◇∇⇨1 : ◇∇ ⇒ 1``,
   | ``△ ⊣ □``, ``◇ ⊣ ∇``
   | ``◇∇ ≅ 1``, ``◇△ ≅ 1``, ``□∇ ≅ 1``", "no"
   "``ambiflection``", "``Disc``, ``Type``", "| ``△ : Disc → Type``,
   | ``□ : Type → Disc``", "| ``η : 1 ⇒ △□``, ``ε : △□ ⇒ 1``,
   | ``ø : 1 ⇒ 1``,
   | ``△ ⊣ □``, ``□ ⊣ △``, ``□△ ≅ 1``", "no"
   "``guarded``", "``Type``, ``Timed``", "| ``△ : Type → Timed``,
   | ``□ : Timed → Type``,
   | ``▹ : Timed → Timed``", "| ``△ ⊣ □``,
   | ``△□ ⇒ 1``, ``□△ ≅ 1``,
   | ``1 ⇒ ▹``, ``□▹ ≅ □``", "yes"

On the names for these theories that may not be self-explanatory:

* ``local`` indicates a "local geometric morphism", which is the name in topos theory for such an adjoint triple of finite-limit-preserving functors between toposes with the outer adjoints ``△`` and ``∇`` fully faithful.  Note that ``△□`` and ``∇□`` are an adjoint pair of a coreflector and a reflector on ``Type``, so this contains ``spatial`` as a sub-theory.
* ``tconn`` is short for "totally connected geometric morphism", which is the name in topos theory for such an adjoint triple of finite-limit-preserving functors, with the inner adjoint ``△`` fully faithful.  (The mode theory ``coreflection`` is also known as a merely *connected* geometric morphism.)  Dually to ``local``, here ``◇△`` and ``△□`` are an adjoint pair of a reflector and coreflector, so this contains ``cospatial`` as a sub-theory.
* ``gwpt`` is short for "geometrically well-pointed topos", meaning a geometric morphism ``△ ⊣ □`` having a section ``◇ ⊣ ∇``, in the category of toposes and geometric morphisms, such that the section is a geometric embedding.  This may seem like a curious mode theory; its presence is explained in :ref:`Semantics of modal parametricity`.
* ``ambiflection`` is the two-mode analogue of ``ambiflector``, both a reflection and a coreflection.
* ``guarded`` is a mode theory for "guarded recursion", with ``▸`` called "later" and ``□`` (or ``△□``) called "always"; its use is described in `the MTT paper <https://arxiv.org/abs/2011.15021>`_.

Requests for, or contributions of, new mode theories are very welcome.
