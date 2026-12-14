Typechecking details
====================

Bidirectionality
----------------

Narya's typechecker is bidirectional.  This means that some terms *synthesize* a type, and hence can be used even in a place where the "expected" type of a term is not known, whereas other terms *check* against a type, and hence can only be used where there is an "expected" type for them to check against.  Of the terms we have mentioned so far:

- Function application ``M N`` synthesizes, by first requiring ``M`` to synthesize a function-type ``(x:A) → B``, then checking ``N`` against the input type ``A``, and finally synthesizing the corresponding output ``B[N/x]``.

- Function abstraction ``x ↦ M`` checks against a function-type ``(x:A) → B`` by checking ``M`` against ``B`` in a context extended by a variable ``x:A``.  In particular, this means that the same abstraction term can mean different things depending on what type it is checked against.  For instance, ``x ↦ x`` checks against *any* endo-function type ``A → A``.  (Speaking semantically, however, we do not regard this as "one term having multiple types"; rather we consider that the typechecker is elaborating the ambiguous notation ``x ↦ x`` using contextual information to produce a distinct identity term in each endo-function type.)

- A function abstraction can also synthesize if a type is given for its variable and its body synthesizes.  That is, ``(x:A) ↦ M`` synthesizes by first checking that ``A`` is a valid type, then synthesizing a type ``B`` for ``M`` in a context extended by a variable ``x:A``, and finally synthesizing the type ``(x:A) → B``.  If ``M`` is nonsynthesizing, then ``(x:A) ↦ M`` can also check against a function-type, in which case the supplied type ``A`` is redundant but must match the domain of the function-type.

- Type-forming operators such as ``Type`` and ``(x:A) → B`` synthesize, after requiring their inputs to synthesize.  This might be modified later after universe levels are introduced.

- Variables and constants synthesize their declared types.


Ascription
----------

If you want to use a checking term in a synthesizing position, you have to *ascribe* it to a particular type by writing ``M : A`` (or ``M:A`` by the lexer rules for :ref:`tokens`, assuming ``M`` doesn't end, or ``A`` start, with a special ASCII character notation).  This *checks* ``M`` against the supplied type ``A``, and then itself *synthesizes* that type.

For example, you cannot, in general, directly apply an abstraction to an argument to create a redex as in ``(x ↦ M) N``, since the abstraction only checks whereas a function being applied must synthesize.  But you can if you ascribe it as in ``(x ↦ M : A → B) N``.  In general, ascription tends only to be needed when explicitly writing a redex or something similar.  (However, see :ref:`Checking redexes` below.)

The ascription notation has tightness −ω, and is right-associative, so that ``M : N : P`` means ``M : (N : P)`` (although this would be a very rare thing to need to write).  Since ``↦`` and ``let`` have tightness −ω+1, they parse inside it, so that for instance ``x ↦ M : A → B`` means ``(x ↦ M) : (A → B)``.

*Side note:* The coexistence of type ascription and NuPRL/Agda-style dependent function-types leads to a potential ambiguity: ``(x : A) → B`` could be a dependent function type, but it could also be a *non-dependent* function type whose domain ``x`` is ascribed to type ``A`` (which would therefore have to be a type universe).  Narya resolves this in favor of the dependent function type, which is nearly always what is intended.  If you really mean the other you can write it as ``((x : A)) → B`` or ``((x) : A) → B``; but I can't imagine why you would need to do this, since the only possible ambiguity is when ``x`` is a variable (or a list of variables), and variables and constants (and application spines of such) always synthesize their type anyway and thus don't need to be ascribed.


Checking redexes
----------------

As noted above, a redex ``(x ↦ M) N`` cannot *in general* be checked or synthesized, since there is not enough information to deduce which function-type the abstraction should belong to.  However, sometimes that information can be deduced from other sources.  Specifically:

- As noted above, if the domain type of an abstraction is indicated explicitly, and its body synthesizes, then the whole abstraction synthesizes.  Thus, if ``M`` synthesizes, then ``((x : A) ↦ M) N`` also synthesizes.  Specifically, if ``A`` is a valid type, and ``M`` synthesizes a type ``B`` in context extended by a variable ``x:A``, and ``N`` checks against type ``A``, then the whole redex synthesizes the result ``B[N/x]`` of substituting ``N`` for ``x`` in the type ``B``.

- If the domain is still indicated explicitly but the abstraction body ``M`` does not synthesize, but the entire redex is used in a *checking* position, Narya assumes that the function-type is non-dependent and checks the body of the abstraction against the overall result type.  That is, ``((x : A) ↦ M) N`` can check against a type ``B`` (not depending on ``x``) if ``M`` checks against ``B`` (and ``N`` checks against ``A``).

- If the domain is not indicated explicitly, it can be obtained if the argument ``N`` synthesizes.  Thus, if both the body ``M`` and the argument ``N`` synthesize, so does a redex ``(x → M) N``; while if only ``N`` synthesizes, a redex ``(x → M) N`` can check assuming the function is non-dependent.

Checking ordinary redexes is not usually very useful; usually you want :ref:`Let-binding` instead.  However, it becomes more useful with higher-dimensional redexes; see :ref:`Observational higher dimensions`.


Let-binding
-----------

Ordinary let-binding
^^^^^^^^^^^^^^^^^^^^

Writing ``let x ≔ M in N`` binds the local variable ``x`` to the value ``M`` while typechecking and evaluating ``N``.  The unicode ≔ is interchangeable with the ASCII ``:=``.  Computationally, ``let x ≔ M in N`` is equivalent to ``(x ↦ N) M``, but it also binds ``x`` to the value ``M`` while typechecking ``N``, which in a dependent type theory is stronger.

The term ``M`` is required to synthesize.  Thus ``let x ≔ M : A in N`` is a common idiom, and can be written alternatively as ``let x : A ≔ M in N``.  Conversely, when ``M`` synthesizes, you can also write ``let x : _ ≔ M in N`` to mean ``let x : M in N``; this becomes more useful with :ref:`Modal let-bindings`.

The body ``N`` can either check or synthesize, and the let-binding as a whole inherits this from it: if ``N`` synthesizes a type then the let-binding synthesizes the same type, while if ``N`` checks then the let-binding checks against a type that is passed on to ``N`` to check against.  The let-binding notation is right-associative with tightness −ω.

Let-binding a tuple pattern
^^^^^^^^^^^^^^^^^^^^^^^^^^^

If ``M`` belongs to a :ref:`record type<Record types and tuples>`, you can bind variables to all of its fields at once by writing a *tuple pattern* in place of the variable, as in ``let (a, b) ≔ M in N``.  If ``M`` belongs to ``Σ A B`` with fields ``fst`` and ``snd``, this is equivalent to ``let a ≔ M .fst in let b ≔ M .snd in N``, except that ``M`` is typechecked and evaluated only once.  In particular, while typechecking ``N`` the variables ``a`` and ``b`` are bound to the values ``M .fst`` and ``M .snd``, and that is how they appear in the context of a hole.

A tuple pattern is written like a :ref:`tuple<Tuples>`, and its components are matched up with the fields of the record type in the same way: a labeled component ``fld ≔ x`` gets the field ``fld``, and the unlabeled components get the remaining fields in the order they were declared in the record type.  Every field of the record type must occur exactly once.  Each component can be a variable, a blank ``_`` that binds an anonomyous variable, or another tuple pattern, so that for instance ``let ((a, b), c) ≔ M in N`` binds ``a``, ``b``, and ``c`` to ``M .fst .fst``, ``M .fst .snd``, and ``M .snd``, while ``let (snd ≔ b, _) ≔ M in N`` binds only ``b`` to ``M .snd``.  As with tuples, an unlabeled tuple pattern with one component must be written ``(_ ≔ x)``.

Unlike in a :ref:`match against a tuple pattern<Matching against tuple patterns>`, the components of a tuple pattern in a let-binding can't be constructor patterns, and even if ``M`` is a variable it is not refined: the variables of the pattern are simply bound to its fields.  Otherwise, a let-binding of a tuple pattern behaves like an ordinary let-binding.  The term ``M`` must synthesize, or the type can be given as in ``let (a, b) : Σ A B ≔ M in N``.  The let-binding can be :ref:`modal<Modal let-bindings>`, in which case the variables are bound with its modality.  If the record type has :ref:`modal fields<Modal records and codata>`, the variable for such a field is bound, like the corresponding component of a tuple, behind a lock by the right adjoint of the field's adjunction: its modality is that of the let-binding composed with that right adjoint, and its value is the projection of ``M`` with the left adjoint, such as ``(M :♭| _) .fld``.  Also as for a tuple, a modal field that disappears at the dimension of ``M`` must be omitted from the pattern.

Recursive let-binding
^^^^^^^^^^^^^^^^^^^^^

An ordinary let-binding is not recursive: the variable ``x`` cannot appear in the term ``M``.  This is intentional and enables a common idiom where ``x`` shadows a previously existing variable of the same name in ``N``, while the *previous* variable of that name can appear in ``M``, thereby creating the illusion that the value of that variable has been "changed".  For instance, ``let x ≔ x + 1 in`` has the appearance of incrementing the value of ``x``.

However, it is possible to define a recursive let-binding by writing ``let rec`` instead of ``let``.  (Note that ``let`` and ``rec`` are two keywords separated by a space.)  In this case, the variable ``x`` *can* appear in ``M``, and of course shadows any previously defined variable of the same name in ``M`` as well as in ``N``.  In a recursive let-binding the type of ``M`` must be given explicitly (as with a top-level ``def`` which can also be recursive): the only valid syntax is ``let rec x : A ≔ M in N``.  (Recursive let-bindings are also treated "generatively", like let-bindings that include matches or comatches; see :ref:`Matches in terms and case trees`.)

A family of mutually recursive let-bindings can be defined by prefixing the second and later with the keyword ``and`` instead of ``let rec``, yielding ``let rec x : A ≔ M and y : B ≔ N in P``.  See :ref:`Mutually recursive let-bindings`.

Let-only binding
^^^^^^^^^^^^^^^^

In an ordinary or recursive let-binding, the body is typechecked in the ambient context with the let-bound variables added.  A third kind of let-binding allows you to specify the *entire* context of the body, without inheriting anything from the ambient.  If you write ``let only x : A ≔ M and y : B ≔ N in P``, then *only* the variables ``x`` and ``y`` will be in scope in ``P``, not any of the other variables previously in the context.  The values such as ``M`` and ``N`` can use all the other variables previously in scope, but their types can only use variables occurring previously in the ``let only``: thus the first type ``A`` must be defined in the empty context, without using any variables, while the second type ``B`` can use the first variable ``x:A``, and so on.  The body term ``P`` must synthesize (otherwise, you must ascribe it).

In contrast to ordinary and recursive let-binding, the variables are *not* bound to the supplied terms when typechecking the body of a ``let only``.  Indeed, this would not even make sense, since those values are defined in the ambient context.  Instead, these variables are treated as free (unbound) when typechecking the body.  They are only bound to the supplied values when *evaluating* the expression.

Semantically, a ``let only`` defines an entirely new context consisting of the supplied types, such as ``(x:A, y:B)``, then synthesizes a term ``P`` in that context, and then applies a substitution (context morphism) from the ambient context to the new one consisting of the supplied terms, such as ``(M,N)``.  This is not usually extremely useful; it becomes a little more useful in the :ref:`modal case <Modal let-only>`, but its primary purpose is for printing metavariables.


Eta-conversion and case trees
-----------------------------

Functions satisfy undirected η-conversion (in addition to the obvious directed β-reduction).  That is, while neither of ``x ↦ f x`` or ``f`` *simplifies* to the other, they are considered equal for the purposes of typechecking (they are "convertible").  The way this works is that the equality-checking algorithm is type-sensitive, and when comparing two terms at a function type it first applies them to a fresh variable, and ``(x ↦ f x) y`` then reduces to ``f y``.

In addition, constants defined as functions do not reduce until they are applied to all of their arguments, including both arguments declared as parameters (before the colon) and those not so declared.  For instance, if we define addition of Church numerals as

.. code-block:: none
   
   def cplus (A:Type) (m n : (A → A) → (A → A)) : (A → A) → (A → A) ≔
     f x ↦ m f (n f x)

then ``cplus A (f x ↦ f x) (f x ↦ f x)`` (i.e. "1 + 1") doesn't reduce to ``(f x ↦ f (f x))`` because it is not fully applied, whereas ``cplus A (f x ↦ f x) (f x ↦ f x) f x`` does reduce to ``f (f x)``.

.. code-block:: none

   echo cplus A (f x ↦ f x) (f x ↦ f x)

   cplus A (f x ↦ f x) (f x ↦ f x)
     : (A → A) → A → A

However, ``cplus A (f x ↦ f x) (f x ↦ f x)`` is still *convertible* with ``(f x ↦ f (f x))`` because equality-checking does η-conversion.  To display the body of a constant defined as a function, use the interactive ``about`` command instead of ``echo``.

.. code-block:: none

   about cplus A (f x ↦ f x) (f x ↦ f x)
  
   f x ↦ f (f x)
     : (A → A) → A → A

More generally, the definition of a constant is not just a term, but something called a *case tree*, which can contain internal nodes of different sorts and ends in ordinary terms at its leaves.  Evaluation of such a constant, applied to arguments, does not reduce to anything unless the arguments are sufficient and sufficiently informative for the evaluation to reach a leaf.  In fact *every* defined constant in Narya is actually defined to equal a case tree, even if it consists only of a single leaf.

So far, the only kinds of case tree node we have seen are abstractions and let-bindings.  The requirement for abstractions in a case tree to reduce is just that the function receives enough arguments to β-reduce all the abstractions, and let-bindings in a case tree reduce if their body does.  Thus, in particular, an abstraction directly inside a let-binding, such as that over ``y`` above, must also receive an argument before the definition reduces.  Other kinds of case tree nodes, with their own reduction rules, include :ref:`tuples<Tuples>`, :ref:`matches<matching>`, and :ref:`comatches<copattern matching>`, as well as canonical types such as :ref:`record types<Record types and tuples>`, :ref:`datatypes<Inductive datatypes and matching>`, and :ref:`codatatypes<Codatatypes and comatching>`.

Since abstractions and let-bindings can also occur at arbitrary positions in a term, there is some potential ambiguity in a definition containing these: are they part of the case tree, or part of a unique body term?  The rule to resolve this is that the case tree includes *as much as possible*.  Once another kind of term is encountered that cannot be a case tree node, then that term and all its sub-terms (including any abstractions or let-bindings) are part of the leaf.  Thus, for instance, in

.. code-block:: none
   
   def foo : A → B → C ≔ 
      x ↦ 
      let y ≔ M in
      y ↦
      f (z ↦ N)

the abstractions over ``x`` and ``y`` are part of the case tree, as is the let-binding, but the abstraction ``z ↦ N`` is not.  Thus, ``foo`` and ``foo a`` will not reduce, but ``foo a b`` will reduce.  This behavior is usually what you want, but if you really want to define a constant that reduces to an abstraction before it receives an argument you can wrap it in a no-op redex:

.. code-block:: none
   
   def id (A:Type) : A → A
        ≔ ((f ↦ f) : (A → A) → (A → A)) (x ↦ x)

Since a function application cannot be part of a case tree, it goes into the body term, including the abstraction over ``f``; thus ``id A`` will reduce to ``x ↦ x``.  Unfortunately the identity function has to be ascribed, as always whenever you write an explicit redex.  A slightly less verbose way to achieve this is to let-bind the abstraction to a variable and then return the variable, since let-bindings are fully evaluated before being assigned to a variable:

.. code-block:: none
   
   def id (A:Type) : A → A
        ≔ let id' : A → A ≔ (x ↦ x) in id'

However, the type ``A → A`` still has to be written again, since a let-binding must synthesize.  If there is significant demand for it, we may implement a less kludgy way to force transitioning from case tree nodes to a leaf.


Error reporting
---------------

When you run Narya on some code --- which may include various source files, the files they import, command-line execution strings, and interactively given commands --- its primary obligation is to either (1) verify that all the code is correct, or (2) report *at least one error* showing a place where the code is incorrect.  In the second case, you can fix that error, re-run Narya and perhaps get another error, and so on until the code is correct.

Although Narya is not *obligated* to report more than one error at a time, it tries to make your life easier by reporting as many errors as possible at once.  It is not always possible, even in theory, to report *all* the errors at once.  This is already true for ordinary programming languages, and becomes even more true in a dependently typed language where later pieces of code can't in general even be typechecked without knowing the value of previous ones.  However, there are many situations in which it is possible to continue on past an error and check more code.  For instance, if the first component of a non-dependent tuple fails, that does not interfere with checking the other components; and if one definition in a file fails, there may be many later definitions that don't depend on it.

It's not guaranteed that Narya will be able to find *all the possible* errors that could be reported at once.  If there is an error that could be reported at the same time as some previous error but isn't, that is not a bug, but adding the ability to report it is a feature enhancement request.  Similarly, it's not guaranteed that later-reported errors will always be "true" errors; they might be accidents that will disappear when some earlier error is fixed.  If you find such a "phantom" error, it is not a bug, but preventing it from being reported is a feature enhancement request.
