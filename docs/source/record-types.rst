Record types and tuples
=======================

We now describe the various other classes of types that can be defined by the user, starting with the simplest, record types.

Defining record types
---------------------

A record type is defined by a number of *fields*, each with a declared type.  A constant of type ``Type`` can be defined to be a record type in a ``def`` statement by using the keyword ``sig`` and listing the fields with their types in parentheses, separated by commas.  For instance, we could bundle a type with an operation on it:

.. code-block:: none
   
   def Magma : Type ≔ sig (
      t : Type,
      op : t → t → t,
      )

The trailing comma after the last field is optional.  (By the lexing rules for :ref:`tokens`, no space is required around the commas, unless they follow a type that is expressed using a notation that ends with another special ASCII character.)  Note that later fields can depend on the values of previous fields, by name.  The names of fields must be valid local variable names, i.e. identifiers not containing periods.

Several consecutive fields with the same type can be combined, as in ``sig (fst snd : A)``.  This means the same as ``sig (fst : A, snd : A)``, except that the type ``A`` is processed and typechecked only once, outside the scope of all the fields that share it: thus it can refer to earlier fields, but not to any of the fields in its own group.

Although this command may look like it is defining ``Magma`` to equal a pre-existing type denoted ``sig (t:Type, op:t→t→t)``, in fact it declares ``Magma`` to be a *new* type that didn't previously exist and doesn't reduce to anything else.  We say that the syntax form ``sig`` is *generative*, or that record types are *nominal*.  In particular, therefore, declaring another identical-looking type:

.. code-block:: none

   def Magma' : Type ≔ sig (
      t : Type,
      op : t → t → t,
      )

will yield a different result: ``Magma`` and ``Magma'`` are not convertible (although they will be isomorphic).

Like any definition, record types can have parameters.  For example, Σ-types are just a record type that can be defined by the user, if you wish:

.. code-block:: none
   
   def Σ (A : Type) (B : A → Type) : Type ≔ sig (
      fst : A,
      snd : B fst,
      )

However, we consider it better style in general to use specialized record types rather than generic Σ-types, as it provides better error-checking and documentation of the meaning of the fields.  It is also probably more efficient to use one record type with a lot of fields than an iterated Σ-type.  In the future we plan to implement metaprogramming-like capabilities for proving theorems about arbitrary record types, so that using them in preference to generic Σ-types does not entail a loss of expressivity.

By the way, note that we can define a :ref:`binding notation <Binding notations>` for ``Σ`` such as:

.. code-block:: none

   notation(2) (x : A) "×" B … ≔ Σ A (x ↦ B)

This can then be used either dependently or non-dependently: ``(x : A) × B x`` means ``Σ A (x ↦ B x)``, while ``A × B`` means ``Σ A (_ ↦ B)``.  The ``…`` makes it right-associative, so that ``(x : A) × (y : B x) × C x y`` means ``Σ A (x ↦ Σ (B x) (y ↦ C x y))``.

The fact that parameters can equivalently be abstracted over in the type and the term applies also to record type declarations.  That is, the above definition of Σ-types is entirely equivalent to

.. code-block:: none

   def Σ : (A:Type) → (A → Type) → Type ≔ A B ↦ sig (
      fst : A,
      snd : B fst,
      )

A record type can have only one field:

.. code-block:: none

   def wrapped_nat : Type ≔ sig ( unwrap : ℕ )

or even zero fields:

.. code-block:: none
   
   def ⊤ : Type ≔ sig ()

Tuples
------

To define an element of a record type we use a *tuple*, which consists of components separated by commas inside parentheses.  The most explicit kind of tuple labels each component by name, for instance:

.. code-block:: none
   
   def nat.magma : Magma ≔ (
      t ≔ ℕ,
      op ≔ plus,
      )

Again, the trailing comma is optional, the Unicode ≔ can be replaced by ASCII ``:=``, and neither of them normally requires surrounding space.  In this explicit version, the order of the fields doesn't matter: the above is equivalent to

.. code-block:: none
   
   def nat.magma : Magma ≔ (
      op ≔ plus,
      t ≔ ℕ,
      )

Note that whatever order they are written in a tuple, the fields will always be *typechecked* in the order specified in the *record type declaration*.  This is necessary because the types of later fields can depend on the values of earlier ones.

The names of the fields in a tuple can also be replaced by underscores or omitted entirely, and in this case the fields are taken from the type definition *in the order given there*.  If some fields are named and others are not, the unnamed fields are matched up with the fields in the type that aren't named explicitly in the tuple, again in order.  Thus, we can also write the above tuple as any of the following:

.. code-block:: none
   
   (ℕ, plus)
   (_ ≔ ℕ, _ ≔ plus)
   (ℕ, op ≔ plus)
   (t ≔ ℕ, plus)
   (op ≔ plus, ℕ)
   (plus, t ≔ ℕ)

but not, of course, ``(plus, ℕ)`` since that would try to interpret ``plus`` as the value of the field ``t``.  Unlabeled tuples are convenient for small examples, including familiar cases such as ``(0,0) : ℝ × ℝ``, but for records with large numbers of fields they are discouraged as being hard to understand and brittle.  (But some mathematicians do like to write, for instance, ``(G,m,e,i,a,l,r,v) : Group``, and that is allowed.)

As this discussion suggests, tuples *check*, and do not synthesize.  In particular, this means that, as for function abstractions, the same tuple can mean different things when checked at different types.  An unlabeled tuple ``(a,b)`` can check at *any* record type with two fields for which `a` checks at the type of the first field and ``b`` at the type of the second (possibly depending on the value of ``a``).  A labeled tuple such as ``(fst ≔ a, snd ≔ b)`` can likewise check at any such record type for which the names of the two fields are ``fst`` and ``snd``.  *Field names are not scoped or namespaced*: they belong to a flat global name domain, distinct from that of constants and variables.

Like record types, tuples can have zero fields:

.. code-block:: none
   
   def ⋆ : ⊤ ≔ ()

They can also have only one field, although the naïve notation ``(M)`` isn't allowed for this case since it would clash with ordinary parenthesized terms.  To write a 1-tuple you can label the field, perhaps with an underscore, or you can add a trailing comma:

.. code-block:: none

   def wrapped_zero : wrapped_nat ≔ (unwrap ≔ zero.)
   def wrapped_zero : wrapped_nat ≔ (_ ≔ zero.)
   def wrapped_zero : wrapped_nat ≔ (zero. ,)

Syntactically, tuples are an outfix notation that includes the parentheses, rather than an infix meaning of the comma; thus the parentheses are always required.  Tuples are not associative: neither ``(a, (b, c))`` nor ``((a, b), c)`` can be written as ``(a,b,c)``.  The latter belongs to a record type with three fields, whereas the former two belong to a record type with two fields, one of which is itself a record type with two fields.  (This aligns with the behavior of functional programming languages such as Haskell and OCaml.)


Accessing fields
----------------

If ``M`` belongs to a record type that has a field named ``fld``, then ``M .fld`` extracts the value of this field.  In particular, if ``M`` is a tuple, then this reduces to the corresponding component.  Note the space in ``M .fld``, which distinguishes it from a single identifier named ``M.fld`` in the namespace ``M``.

A field projection ``M .fld`` requires ``M`` to synthesize a record type, and then synthesizes the value of the field ``fld`` in that record type (with any earlier fields that it depends on replaced by the corresponding fields of ``M``).  Thus, if you want to write a "record redex" that creates a tuple and then immediately projects out one of its fields, you need to ascribe the tuple: ``((a, b) : Σ A B) .fst``.

Like unlabeled tuples that default to the order in which fields were declared in the record type, fields can also be projected out by index: ``M .0`` means the zeroth field declared in the record type, ``M .1`` means the first field, and so on.  It's important to note that this is in reference to the order in which fields were declared in the record *type*, not in any tuple, even if labels were used in the tuple to give the components in a different order.  For instance, ``((snd ≔ b, fst ≔ a) : Σ A B) .0`` equals ``a``.  As with tuples, positional field access is convenient for small examples (especially when using positional tuples as well), but confusing and brittle when there are many fields.


Let-binding tuple patterns
--------------------------

If ``M`` belongs to a record type, you can bind variables to all of its fields at once by writing a *tuple pattern* in place of the variable in a :ref:`Let-binding`.  A tuple pattern looks just like a :ref:`tuple<Tuples>`, except that instead of terms it contains new variables to be bound.  For instance, if ``M`` belongs to ``Σ A B`` with fields ``fst`` and ``snd``, then ``let (a, b) ≔ M in N`` is equivalent to ``let a ≔ M .fst in let b ≔ M .snd in N``, except that ``M`` is typechecked and evaluated only once.  In particular, while typechecking ``N`` the variables ``a`` and ``b`` are bound to the values ``M .fst`` and ``M .snd``.

A tuple pattern is written like a :ref:`tuple<Tuples>`, and its components are matched up with the fields of the record type in the same way: a labeled component ``fld ≔ x`` binds ``x`` to the value of the field ``fld``, while the unlabeled variables are bound to the remaining fields in the order they were declared in the record type.  Every field of the record type must occur exactly once, although you can write ``_`` in place of a variable name to omit that binding (the variable will then be given an anonymous name).

Tuple patterns can also be nested; for instance, ``let ((a, b), c) ≔ M in N`` binds ``a``, ``b``, and ``c`` to ``M .fst .fst``, ``M .fst .snd``.  As with tuples, an unlabeled tuple pattern with one component must be written ``(_ ≔ x)`` or ``(x,)``.


Matching against tuple patterns
-------------------------------

An element of a record type can also be matched against a tuple pattern, as in ``match u [ (a, b) ↦ N ]``.  A tuple pattern is written like a tuple, and its components are matched up with the fields of the record type in the same way as those of a tuple or of a :ref:`let-binding of a tuple pattern<Let-binding a tuple pattern>`, but in a match the components can themselves be any patterns, including constructor patterns and further tuple patterns.  Since a record type has only one "constructor", a match against a tuple pattern has only one branch, unless it is part of a :ref:`deep or multiple match<Multiple and deep matches>`, as in

.. code-block:: none

   def Σbool (P : Bool → Type) (f : P true. → P false.) (u : Σ Bool P) : P false. ≔ match u [
   | (true., p) ↦ f p
   | (false., p) ↦ p ]

If the discriminee ``u`` is a free variable, the match *splits* it into its fields, like a :ref:`variable match<Variable matches>` against a datatype with one constructor: new variables ``a`` and ``b`` are introduced for its fields, and ``u`` is replaced by the tuple ``(a, b)`` in the goal and in the types of the other variables of the context.  If ``u`` is a :ref:`modal<Modal type theory>` variable, the new variables get the same modal annotation, and as for datatypes this annotation can be given as a window modality ``match (u :μ| _) [ … ]``; but since record types have η-conversion, any modality can be the window of a match against a tuple pattern.  Similarly, the new variable for a :ref:`modal field<Modal records and codata>` is annotated, like the corresponding component of a tuple, by the window modality composed with the right adjoint of the field's adjunction.  Thus further matches against ``a`` and ``b`` can refine the goal and the context in turn: in the above example, the type of ``p`` in the first branch is ``P true.``.  Because of η-conversion for record types, the split always computes, with ``a`` and ``b`` being the fields ``u .fst`` and ``u .snd`` of whatever ``u`` is.

If the discriminee is not a free variable, or the match isn't in a checking context, then nothing is refined.  As for a match against a datatype whose discriminee is not a variable, the new variables are still free variables, but now they are unrelated to the discriminee: the body is checked against the same goal, which therefore can't usefully depend on the discriminee (and in synthesizing position, the type of the body mustn't depend on the new variables).  Further matches against the new variables can still refine the types of the others, so that for instance ``match g t [ (true., p) ↦ f p | (false., p) ↦ p ]`` works with ``g t : Σ Bool P`` if the goal doesn't depend on ``g t``.  The same happens if the discriminee is a variable that can't be split, such as one that is behind a lock or let-bound to something other than a free variable.  (As for a datatype, a variable let-bound to a free variable is split like that variable.)  In all these cases Narya emits a hint, since you may have been expecting a refinement, or for the variables to be bound to the fields of the discriminee; for the latter, use a :ref:`let-binding of the tuple pattern<Let-binding a tuple pattern>` instead, such as ``let (a, b) ≔ g t in N``.  The hint can be silenced by writing ``match g t return _ [ … ]``.  In any case, the split computes as before, with the new variables being the fields of the discriminee.

If the discriminee belongs to a higher-dimensional record type, such as ``u : Id (Σ A B) u₀ u₁``, then the match must use the cube abstraction ``⤇``, as in ``match u [ (a, b) ⤇ N ]``, since a higher-dimensional match using ``↦`` must name all the boundary variables (see :ref:`Cubes of variables`) and a tuple pattern has no place for them.  Like a match against a higher-dimensional version of a datatype, such a *higher-dimensional split* splits ``u`` together with its boundary ``u₀`` and ``u₁``.  The new variables ``a`` and ``b`` are then cube variables, with ``a.0 : A``, ``a.1 : A``, and ``a.2 : Id A a.0 a.1``, and so on, and ``u₀``, ``u₁``, and ``u`` are replaced by ``(a.0, b.0)``, ``(a.1, b.1)``, and ``(a.2, b.2)``.  This also works if ``u`` is a cube variable, as in ``u ⤇ match u [ (a, b) ⤇ N ]``.  Unlike for a datatype, however, the boundary of ``u`` needn't consist of free variables: the boundary of a datatype behaves like an index, which is determined by the constructor, but the boundary of a record type behaves like a parameter, which only determines the types of the fields.  So a face of the boundary of ``u`` that is not a free variable is simply not replaced; instead the corresponding faces of the new cubes are let-bound to its fields, so that ``u`` can still be replaced by the tuple of the new variables.  But ``u`` itself must be a free variable for anything to be refined; otherwise nothing is, even if its boundary consists of free variables.  In that case, as for a zero-dimensional split, the top faces ``a.2`` and ``b.2`` of the new cubes are free variables unrelated to ``u``; but their boundaries, like the boundary of ``u``, behave like parameters, so they are let-bound to the fields of the boundary of ``u``, such as ``a.0 ≔ u₀ .fst``, and so ``(a.2, b.2)`` belongs to the same type ``Id (Σ A B) u₀ u₁`` as ``u``.  As for a zero-dimensional split, the new cubes of variables get the annotation of a modal discriminee, or the window modality if one is given, composed for a modal field with the right adjoint of its adjunction.  A higher-dimensional split of an element of a record type with intrinsic dimension, such as a :ref:`Gel-type<Bridge types of the universe>`, splits only the faces of the discriminee that belong to the record type: for instance, if ``g : Gel⁽ᵉ⁾ (Id A) (Id B) (Id R) a₂ b₂ g₀ g₁``, then ``match g [ (r,) ⤇ N ]`` replaces ``g₀``, ``g₁``, and ``g`` by ``(r.0,)``, ``(r.1,)``, and ``(r.2,)``, while the faces ``a₂`` and ``b₂`` in ``A`` and ``B``, like the boundary of a zero-dimensional element of ``Gel A B R``, behave like parameters.  So when they are separate variables, they are left alone; but if they are faces of the same cube variable as the discriminee, as in ``x ⤇ match x.2 [ (ungel ≔ r) ↦ N ]`` with ``x.2 : Gel A B R x.0 x.1``, then the new variable ``r``, whose type mentions ``x.0`` and ``x.1``, can't be placed between them and ``x.2`` in the context, since a cube variable is a single entry.  So in this case ``x.0`` and ``x.1`` are also replaced, by the faces of a new cube of variables placed before ``r``.  In hole contexts, these new variables are displayed as ``x.0`` and ``x.1`` in place of the faces they replace, followed by ``r : R x.0 x.1`` and then ``x.2 ≔ (ungel ≔ r)``.  If the record type has a :ref:`modal field<Modal records and codata>` with a nonparametric modality, such as the field ``a`` of ``M ≔ sig ( (x :♭| _) .a : Bool, y .b : Bool )`` under ``-discrete-spatial``, which disappears at the dimension of the split, it still exists at the vertices of the discriminee; so the pattern must include it, but the cube of new variables for it is missing its faces where the field disappears.  For instance, splitting ``u : Id M u₀ u₁`` against ``(p, q)`` introduces ``p.0`` and ``p.1`` but no ``p.2``, replacing ``u₀`` by ``(p.0, q.0)`` and ``u`` by ``(b ≔ q.2)``.  Otherwise, nonparametric modalities do not remove any faces of the new variables: if ``u`` is annotated by a nonparametric modality, then so are ``a.0``, ``a.1``, and ``a.2``.

A match against a tuple pattern can also be given an explicit motive, as for a :ref:`datatype<Explicitly dependent matches>`, such as ``match M return v ↦ P v [ (a, b) ↦ N ]``.  As when ``M`` is not a variable, nothing is refined and the new variables are free; but now ``N`` is checked against ``P (a, b)``, and the match synthesizes ``P M``.  Thus, with ``P (g t)`` as the goal, ``match g t return v ↦ P v [ (true., p) ↦ x p | (false., p) ↦ y p ]`` works if ``x p : P (true., p)`` and ``y p : P (false., p)``.  Unlike for a datatype, the motive of a higher-dimensional split doesn't abstract over the boundary of the discriminee, since that behaves like a parameter: if ``M : Id (Σ A B) M₀ M₁``, then in ``match M return v ↦ P v [ (a, b) ⤇ N ]`` the motive is a type family over ``Id (Σ A B) M₀ M₁``, the boundaries of the new cubes are let-bound to the fields of ``M₀`` and ``M₁`` as above, and ``N`` is checked against ``P (a.2, b.2)``.  If you need the boundary of a new variable to be free, so that a further match against that variable can refine its type, you can match against the boundary as well.


Parsing field projections
-------------------------

Field projections behave like a symbol-free left-associative infix operator of tightness +ω, and can therefore be interspersed with ordinary applications to form an "elimination spine": ```f a .fld b`` means ``((f a) .fld) b``, in which we successively "eliminate" ``f`` by applying it to an argument (the elimination rule of a function type), project out a field (the elimination rule of a record type), and then apply it to another argument.  Indeed, it can sometimes be helpful to think of an element of a record type as a "function" and of ``M .fld`` as "applying" it to the field name as an "argument".

It must be emphasized that *field projections bind with the same tightness as function application*, similarly associating to the left.  This applies even if the argument preceeding the field ends with a special character so that a space is not required, e.g. ``f (g a).fld b`` means ``((f (g a)) .fld) b``.  If you mean to project the field from ``g a``, you must write ``f ((g a).fld) b``, or better ``f (g a .fld) b``.  This convention differs from field projections in many functional languages such as OCaml and Haskell (although it matches the behavior of Agda), but we believe it is the correct choice in a language where function application is denoted by juxtaposition.  For example, in a language like Java where function calls are parenthesized, one frequently finds an idiom like

.. code-block:: none

   object.methodOne(x, y, z)
     .methodTwo(a, b)
     .methodThree(c, d, e)
     .methodFour()

to call a sequence of methods on each other's outputs.  In Narya and Agda, you can write the same thing even more simply without the parentheses:

.. code-block:: none

   object .methodOne x y z
     .methodTwo a b
     .methodThree c d e
     .methodFour

But in a language with application by juxtaposition but where field projection binds tighter than function application, such as OCaml and Haskell, you have to write lots of silly parentheses:

.. code-block:: none

   (((object.methodOne x y z)
     .methodTwo a b)
     .methodThree c d e)
     .methodFour

Eta-conversion and reduction
----------------------------

Records satisfy η-conversion: two elements of a record type whose components are field-wise convertible are themselves convertible.  For instance, if ``M : Σ A B``, then ``M`` is convertible with ``(M .fst, M .snd)``, although neither reduces to the other.  In particular, if a record type has zero fields, then it has a unique element ``()`` up to convertibility; and if it has only one field, it is definitionally isomorphic to the type of that field.

In addition, tuples are allowed as nodes in a case tree.  Thus, a constant that is defined to directly equal a tuple, or an abstracted tuple, or a tuple inside a let-binding, does not *reduce* to that tuple directly: it only reduces when a field is projected.  (Now we see why case trees are *trees*, as with tuple nodes they can in fact ramify into multiple branches.)  For instance, if we have

.. code-block:: none

   def pair (a:A) (b:B a) : Σ A B ≔ (a,b)

then ``pair a b`` doesn't reduce to ``(a,b)``.  But ``pair a b .fst`` does reduce to ``a`` and ``pair a b .snd`` does reduce to ``b``, which in turn means (by η-conversion) that ``pair a b`` is *convertible* with ``(a,b)``.  And, as usual, we can display the definition with ``about``.  Similarly, abstractions *inside* a tuple are also still part of the case tree, and block reduction until applied to all their arguments: if we have

.. code-block:: none

   def unpairfn (f : A → B × C) : (A → B) × (A → C) ≔ (x ↦ (f x).fst, x ↦ (f x).snd)

then ``unpairfn f .fst`` does not reduce until applied to a further argument.  As with abstractions, you can force such reduction by wrapping the term in an identity function.


Eta-expansion and opacity
-------------------------

Often the behavior described above is convenient, e.g. when printing a term belonging to a large record type with many fields, such as ``ℤ : Ring`` or ``Grp : Cat``, you don't want to see the explicit definitions of all the fields.  However, there are times when you do want to see the definitions of the fields, and for this purpose you can change the "opacity" of a record type using :ref:`Attributes`.

Opacity attributes do *not* affect convertibility of terms; η-conversion is always valid internally.  Opacity attributes only affect how terms are *displayed* to the user.  (If you want a record-like type without η-conversion, use a non-recursive codatatype; see :ref:`Codatatypes and comatching`.)

To explain the opacity attributes, suppose that with the definitions above, we also have

.. code-block:: none

   axiom x : A × ⊤
   def y : A × ⊤ ≔ (a, ⋆)
   def z : A × ⊤ ≔ (a, ())

We now list the opacity attributes, along with how altering the opacity of ``prod`` (but not ``⊤``) would change the printing behavior of the above terms.

- ``opaque``: This is the default setting, as described above: no η-expansion happens, so only terms that are syntactically tuples outside of a case tree are printed as tuples.  If ``prod`` is opaque, then:

   - ``x`` is printed as ``x``
   - ``y`` is printed as ``y``
   - ``z`` is printed as ``z``
- ``transparent``, a.k.a. ``transparent labeled``: When a record type is transparent, *all* terms belonging to that record type are η-expanded before being printed.  By default, η-expanded tuples are printed with labels; the alternate attribute name ``transparent labeled`` emphasizes this.  If ``prod`` is transparent labeled, then:

   - ``x`` is printed as ``(fst ≔ x .fst, snd ≔ x .snd)``
   - ``y`` is printed as ``(fst ≔ a, snd ≔ ⋆)``
   - ``z`` is printed as ``(fst ≔ a, snd ≔ z .snd)``.  Note that ``z .snd`` is not η-expanded to ``()`` because it belongs to the record type ``⊤`` which we are assuming is still opaque.
- ``transparent positional``: Like ``transparent labeled``, but η-expanded tuples are printed positionally rather than with labeled terms.  If ``prod`` is transparent positional, then:

   - ``x`` is printed as ``(x .fst, x .snd)``
   - ``y`` is printed as ``(a, ⋆)``
   - ``z`` is printed as ``(a, z .snd)``
- ``translucent``, a.k.a. ``translucent labeled``: When a record type is translucent, terms belonging to that record type are η-expanded before being printed if and only if they are a tuple in a case tree.  Note that this does not guarantee that all or any of their fields will evaluate completely; any field whose case tree branch is stuck will be printed as a projection, as in the transparent case.  If ``prod`` is translucent labeled, then:

   - ``x`` is printed as ``x``
   - ``y`` is printed as ``(fst ≔ a, snd ≔ ⋆)``
   - ``z`` is printed as ``(fst ≔ a, snd ≔ z .snd)``.
- ``translucent positional``: Like ``translucent labeled``, but η-expanded tuples are printed positionally rather than with labeled terms.  If ``prod`` is translucent positional, then:

   - ``x`` is printed as ``x``
   - ``y`` is printed as ``(a, ⋆)``
   - ``z`` is printed as ``(a, z .snd)``

For a record type with zero fields, η-expansion prints all of its elements as ``()``, with no difference between labeled and positional.  And for a record type with one field, positional η-expansion prints its elements as ``(_ ≔ a)``.  There is currently no way to cause the projections in an η-expansion to be printed with positional notation such as ``(x .0, x .1)``.


Self variables for record types
-------------------------------

There is an alternative notation for defining record types, using the same syntax of "self variables" that is always used for :ref:`codatatypes <Codatatypes and comatching>`.  See there for more details; as an example, Σ-types can equivalently be defined by

.. code-block:: none

   def Σ (A : Type) (B : A → Type) : Type ≔ sig (
     x .fst : A,
     x .snd : B (x .fst))

Note that this is just a different notation for record types, not anything like a "codatatype with eta-conversion".  (At present there is no practical difference, but in the future recursion will be forbidden in record types, even those that use the self-variable notation.)  In addition, self-variable syntax cannot be mixed with the usual syntax for defining record types: any given record type declaration must use one or the other consistently for all of its fields.

Arguably, self variable syntax is actually more fundamental.  It's a more faithful representation of what Narya uses internally; it's required when defining :ref:`Gel-types<Bridge types of the universe>` and :ref:`Modal records<Modal records and codata>`; and it's used when printing certain constructions that would be impossible with ordinary field-variable syntax.  So it's good to be aware of it and familiar with it, even if you choose to stick with the usual syntax most of the time.
