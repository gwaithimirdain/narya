Names and notations
===================

Mixfix notations
----------------

When a constant is declared with the ``def`` command, it is always a function that must be applied to all its arguments in the usual way.  For instance, if we define ``ℕ.plus : ℕ → ℕ → ℕ``, then to add two natural numbers we must write ``ℕ.plus 3 5``.  Of course we would prefer to write ``3 + 5``; we can make this possible by associating a *notation* to the constant ``ℕ.plus``.  (Narya's behavior here is like that of Rocq and Lean: we must *first* define a constant, giving it an ordinary name, and *then* additionally associate it to a notation, in contrast to Agda where the notation for a constant *is* its name.)  For instance, here is a command that associates the "infix" notation ``+`` to ``ℕ.plus``:

.. code-block:: none

   notation(1) … m "+" n ≔ ℕ.plus m n

The two central parts of a ``notation`` command are the *pattern*, which in this case is ``m "+" n``, and the *meaning*, which in this case is ``ℕ.plus m n``.  The pattern, on the left-hand side of the ``≔``, describes what the notation looks like when you use it.  It consists of a sequence of interspersed *variables* (here ``m`` and ``n``) and double-quoted *symbols* (here ``"+"``).  When the notation is used, the variables are substituted by arbitrary terms, whereas the symbols appear verbatim (without the double quotes).

The meaning, on the right-hand side of the ``≔``, tells Narya how to interpret the notation when it is used.  In this case, we say that the two terms replacing ``m`` and ``n`` in the notation should be supplied as arguments to the constant ``ℕ.plus``.  Thus, for instance, ``3 + 5`` is interpreted as ``ℕ.plus 3 5``, as we intended.

In general, the pattern can be any sequence of distinct variables and double-quoted symbols.  It can start with either a variable or a symbol, and end with either a variable or a symbol; two or more symbols can appear next to each other, but two variables cannot appear next to each other with no symbols in between; and there must be at least one symbol.

- A pattern like the above ``m "+" n`` that both starts and ends with variables is called *infix*.
- A pattern that starts with a symbol and ends with a variable is called *prefix*, such as unary arithmetic negation ``"-" x`` or logical negation ``"¬" x``.
- A pattern that starts with a variable and ends with a symbol is called *postfix*, such as factorial ``n "!"``.
- A pattern that both starts and ends with symbols is called *outfix* (or sometimes "closed"), such as the absolute value ``"∣" x "∣"``.

The general class of notations that includes infix, prefix, postfix, and outfix notations is known as *mixfix*.  Some examples of notations with more than one symbol are the relation of modular congruence, ``a "≡" b "mod" n``, the typing relation ``Γ "⊢" x "⦂" A``, and the if-then-else test operation on booleans, ``"if" a "then" b "else" c``.  (We cannot use the C-style ``a "?" b ":" c`` since both ``?`` and ``:`` have special meaning to Narya.)  These examples make clear that "symbols" do not have to be symbols in the colloqiual sense, but can also be words; in general a symbol can be any *token* (see :ref:`Tokens`).

The number ``(1)`` in parentheses after the ``notation`` keyword is the *tightness* of the notation.  This governs how it interacts with other notations.  For instance, if ``m "+" n`` is associated to ``ℕ.plus`` and ``m "*" n`` is associated to ``ℕ.times``, then how should we interpret ``m + n * p``?  We are used to the fact that multiplication *binds more tightly* than addition and so this should mean ``m + (n * p)``: this is specified by giving multiplication a higher tightness than addition.  Often tightness is known as *precedence*, but we prefer the word "tightness" to emphasize that higher numbers bind more tightly.

Infix, prefix, and postfix notations *must* have a tightness, while outfix notations must *not* have one.  A tightness must be a *dyadic rational number* (i.e. having denominator a power of 2), written in decimal notation, such as 0, 1, 2, -1, 1.5, 0.75, -0.375, etc.  Infinite tightnesses such as +ω and −ω and −ω+1 also exist, but are reserved for internal use.  The tightness is relevant only on the side(s) where a notation is "open" (both sides for an infix notation, the right for a prefix one, and the left for a postfix one).

Finally, the ellipsis ``…`` at the beginning of the example pattern above indicates that the notation is *left associative*.  This governs how it interacts with other notations having the same tightness (such as, in particular, itself).  For instance, since we declared addition to be left-associative, ``m + n + p`` will be interpreted as ``(m + n) + p``.  If we had declared it to be right-associative instead, with a ``…`` at the *end* of the pattern, then ``m + n + p`` would be interpreted as ``m + (n + p)``.  Of course in the case of addition the two are provably (though not definitionally) equal, but this is not the case for, say, subtraction, which is conventionally left-associative.  An infix notation can be either left- or right-associative or neither, but not both.  A prefix notation can be right-associative or neither, a postfix notation can be left-associative or neither, while an outfix notation cannot be associative.

The general form of the ``notation`` command is therefore:

.. code-block:: none

   notation [(TIGHTNESS)] […] PATTERN […] ≔ HEAD ARGUMENTS

We require the meaning (on the right side of the ``≔``) to have a special form: it must be a *head*, which is either a defined constant or a datatype constructor (see :ref:`Inductive datatypes and matching`), followed by a list of *exactly the same variables* that appear in the pattern, though perhaps in a different order (or abstractions over some of them, for notations that bind variables; see :ref:`Binding notations`).  This requirement enables Narya to *print* applications of the head by using the notation, in addition to *parsing* uses of the notation as applications of the head.  A constant can be associated to only one notation for printing it; if additional notations are declared later, they will all remain usable for parsing, but it is unpredictable which of them will be used for printing.  A constructor can be associated to one printing notation for each number of arguments it could be applied to, since the same constructor name could be used at different datatypes with different numbers of arguments.

Every notation is automatically also assigned a *name*, which is obtained from its pattern by replacing the variables with ``_``, concatenating them and the symbols (unquoted) separated by spaces, and surrounding it with guillemets ``«»`` so that it becomes an atomic identifier.  The notation is then associated to this name in the namespace ``notations`` (see :ref:`Importing notations`).

The right-associative function-type notation ``A → B`` is built-in with tightness 0.  Function abstraction ``x ↦ M`` is also right-associative, so you can write ``x ↦ y ↦ M`` (which can also be abbreviated as ``x y ↦ M``), and has tightness −ω+1.  Application ``M N`` is implemented specially since an ordinary notation cannot have two variables next to each other without a symbol in between, but it behaves as though it is left-associative with tightness +ω.  (In particular, a nonassociative prefix notation of tightness +ω, say ``@``, will bind tighter than application, so that ``@ f x`` parses as ``(@ f) x``.  However, there are no such notations yet.)

Parentheses ``( M )`` are defined as an outfix notation, hence with effective tightness +ω.  This emphasizes that the "internal" locations of any notation (those with notation symbols on both sides) behave as if surrounded by parentheses; in particular, notations of any tightness, even −ω, can appear therein without further parenthesization.  Tightness and associativity only control what other notations can appear in the "external" locations that are delimited by a notation symbol on one side only.

In general, ambiguities in parsing are treated as errors.  However, *potential* ambiguities are *not* reported at the time when notations are declared, since this can easily happen accidentally when importing notations from multiple libraries, and causes no problems as long as no ambiguities are actually encountered in parsing.  But an error is reported whenever an ambiguity is encountered during parsing.  In addition, some notation combinations that are not technically ambiguous are not allowed because parsing them correctly would require too much backtracking.  Specifically, the sequence of "inner" operators and variables (that is, the pattern except for any initial variable and ending variable) of one notation is not allowed to be a *prefix* of that of any other notation (including the case when the two are the same).  Thus, for instance, a notation such as ``if CONDITION then EXPR`` cannot coexist with one such as ``if CONDITION then EXPR else EXPR`` (where ``if``, ``then``, and ``else`` are notation symbols): even though *some* uses of these two notations would be unambiguous, if both are declared then an error will be reported as soon as either one is used.

There is one exception to this: if a left-open notation (infix or postfix) is a prefix of one or more left-closed notations (prefix or outfix), then ambiguities in parsing are allowed, and are resolved in favor of the left-open notation.  This is the only possible resolution if ambiguities are to be accepted in this situation, since if a left-closed notation is intended, it can be disambiguated with parentheses, whereas the left-open case cannot.  Useful examples of this situation include:

- Infix binary subtraction ``a - b`` and prefix unary minus ``- a`` using the same symbol ``-``.  As noted, the interpretation of ``a - b`` as the function ``a`` applied to ``- b`` can be disambiguated by writing ``a (- b)``.
- Infix divisibility ``a ∣ b`` and outfix absolute value ``∣ a ∣`` using the same symbol ``∣`` (here 0x223 DIVIDES; using the usual pipe symbol ``|`` is probably inadvisable since that is used in :ref:`data, match<Inductive datatypes and matching>`, :ref:`codata, and comatch<Codatatypes and comatching>` statements).
- Similarly, infix parallelism ``a ∥ b`` and outfix norm ``∥ a ∥``, and so on.  One could also use ``<`` for both infix inequality ``a < b`` and outfix pairing ``<a, b>``, although Narya's built-in pairs use parentheses, and for other kinds of pairs there are other symbols available like ``⟨``, ``⟩``.

If tightness and associativity are not set correctly, this rule can give rise to surprising parses.  For instance, we expect ``- a - b`` to parse as ``(- a) - b`` -- and it does, if prefix minus binds more tightly than infix subtraction -- but if those notations mistakenly have the same tightness, then ``- a - b`` parses as ``- (a (- b))``, which presumably then fails to typecheck since ``a`` is unlikely to be a function.  Similarly, we expect ``a - b - c`` to parse as ``(a - b) - c`` -- and it does, if infix subtraction is left-associative -- but if subtraction is nonassociative, then ``a - b - c`` parses as ``a - (b (- c))``, which then presumably fails to typecheck since ``b`` is unlikely to be a function.

In principle, it would be possible to also allow the dual situation of a *right*-open notation that is a prefix of one or more right-closed notations, but this would be more difficult to parse without backtracking, and I don't know of any important applications for it.


Binding notations
-----------------

A notation can also *bind variables*, like the built-in notations for abstractions and pi-types.  This is specified by giving an argument of the head in the meaning of the notation as an *abstraction* over some of the variables of the pattern, in parentheses.  For example, if ``ex : (A → Type) → Type`` is an existential quantifier over ``A``, we can write

.. code-block:: none

   notation(0) "∃" x "," P … ≔ ex (x ↦ P)

Then ``∃ x, B x`` means ``ex (x ↦ B x)``.  The variables to the left of the ``↦`` in the meaning are called *binders* of the notation, and the variable to the right of it is its *body*.  When the notation is used, a binder must be written as a variable or an underscore, and the term written in place of the body can refer to that variable.  A binder can also be written as a parenthesized ascription of a variable to a type, such as ``∃ (x : A), B x``, which then means the abstraction ``(x : A) ↦ B x`` with an ascribed domain.

An abstraction in the meaning can bind more than one variable, as in ``(x y ↦ b)``, and the meaning can contain more than one abstraction.  Which variables are in scope in which arguments is determined only by the meaning, not by the order in the pattern; for instance, a binder can come after the body that it scopes over, as in ``notation(1) "∫" f "d" x ≔ integral (x ↦ f)``.  As usual, every variable of the pattern must be used exactly once in the meaning, either as an argument (possibly the body of an abstraction) or as a binder.

A variable bound by an abstraction in the meaning can be enclosed in braces to bind it implicitly, as in ``({x} y ↦ b)``, which is then given at a function-type whose first argument is implicit.  And an abstraction can be enclosed in braces instead of parentheses to make it an implicit argument of the head, as in ``f {x ↦ b}``.  These can be combined, as in ``f {{x} ↦ b}``.  In all cases the binders are written the same way when the notation is used.

A slot of the pattern can also be a *typed binder*, written without quotes as a parenthesized ascription of a variable to another variable.  For instance, for Σ-types we can write

.. code-block:: none

   notation(2) (x : A) "×" B … ≔ Σ A (x ↦ B)

The variable ``x`` of a typed binder must be a binder of the notation, and its type ``A`` must be an argument.  When the notation is used, a typed binder is a single term position, at which you can write either a parenthesized ascription ``(x : A)``, which binds the variable ``x`` and gives ``A`` as the argument, or any other term ``A``, which is then the argument while the binder is anonymous.  Thus, as for the built-in pi-types, the same notation can be used both dependently, as in ``(x : A) × B x``, and non-dependently, as in ``A × C``.  (Note that the parentheses and colon of a typed binder are not notation symbols; parentheses can't be notation symbols at all.)

A binder can also be modal (see :ref:`Modal function-types`).  A plain binder accepts a modal ascription, so that if ``ex`` is instead an existential quantifier over ``(x :μ| A)``, the same notation ``∃ x, P`` can be used as ``∃ x, B x`` or ``∃ (x :μ| A), B x``.  A typed binder can be written with a modality in the pattern, such as ``(x :μ| A)``, in which case an ascription written at that position must have the same modality, while an ascription at a typed binder without a modality must have no modality either.  (A term written there that is not an ascription is the type of an anonymous variable, whatever the modality.)  When printing, a typed binder is displayed with its modality.

When the notation is used, a binder can only bind a single variable: it can't be written as a list of variables like ``(x y : A)``, or in braces (even if the abstraction binds it implicitly).  A notation with binders also can't be used in a match pattern, even if its head is a constructor.

If the head of a binding notation is a constant, then each argument of it that is an abstraction must have a function-type with at least as many arguments as the variables that it binds, with the same implicitness (if it has more, then the body of the notation is itself a function).  This is checked when the notation is defined (unfolding definitions, so that a type defined to be a function-type counts as one), along with the requirement that the modality of a typed binder must be that of the corresponding argument of the function-type.  This can't be checked when the head is a constructor, since the datatype that it belongs to isn't determined by its name.

When printing, an application of the head of a binding notation is displayed with the notation only if each of its arguments that should be an abstraction is syntactically an abstraction over that many variables, with the same implicitness, whose variable names are then displayed at the binders.  For instance, ``Σ A (x ↦ B x)`` is displayed as ``(x : A) × B x``, ``Σ A (_ ↦ C)`` as ``A × C``, but ``Σ A B`` as itself.

Comments and strings
--------------------

There are two kinds of comments.  A line comment starts with a backquote ````` and extends to the end of the line.  A block comment starts with ``{``` and ends with ```}``.  Block comments can be nested and can contain line comments, but cannot start inside a line comment.

String literals are surrounded by double quotes, as in ``"hello, world"``.  Currently, double-quoted strings appear in the syntax of some commands, such as ``notation`` and ``import``, but do not exist internally in the language of Narya.


Tokens
------

A Narya source file is expected to be UTF-8 encoded and can contain arbitrary Unicode.  As usual, the code is first *lexed* by separating it into "tokens", and then the sequence of tokens is *parsed* into an abstract syntax tree of notations.  Both identifiers (variable and constant names) and the symbols in a mixfix notation are tokens.  Whitespace (including comments) always creates a token boundary.  And since notation symbols can be made of the same characters that might be in an identifier, whitespace is sometimes necessary to separate identifiers from symbols.  For instance, if ``⋆`` is defined as a binary operator, we cannot write ``x⋆y`` (or even ``1⋆1``) since that would be lexed as a single token.

However, there are the following exceptions to this, where whitespace is not needed to separate tokens:

- The characters ``( ) [ ] { } → ⇒ ↦ ⤇ ≔ ⩴ ⩲ … ⋯``, which either have built-in meaning or are reserved for future built-in meanings, are always treated as single tokens.  Thus, they do not need to be surrounded by whitespace.  This is the case for parentheses and braces in most languages, but in Narya you can also write, e.g., ``A→B`` without spaces.  Many of the non-ASCII characters in this group have ASCII-sequence substitutes that are completely interchangeable: ``-> => |-> |=> := ::= += ... ....``.  Additional characters may be added to this list in the future.

- The characters ``? ! ⁇ ¿ ʔ`` are reserved for :ref:`Holes` and similar features, which are lexed specially (e.g. inside a hole with contents, even comment sequences are swallowed).  They should not be used anywhere else.

- A nonempty string consisting of the characters ``~ @ # $ % & * / = + | , < > : ; - ^`` is always treated as a single token, and does not need to be surrounded by whitespace.  Moreover, such tokens may only be notation symbols, not identifiers.  Note that this is most of the non-alphanumeric characters that appear on a standard US keyboard except for those that already have another meaning (parentheses, backquote, double quote, curly braces) or are allowed in identifiers (period, underscore, and single quote).  In particular:

   - Ordinary algebraic operations like ``+`` and ``*`` can be defined so that ``x+y`` and ``x*y`` are valid.
   
   - This includes the colon, so you can write ``(x:A) → B``, and similarly for the comma ``,`` in a tuple and the bar ``|`` in a :ref:`match<Matching>` or :ref:`comatch<Copattern matching>`.  But the user can also use these characters in other operators.
   
   - The ASCII substitutes for most of the single-token Unicode characters also fall into this category, so you can write for instance ``A->B``.
   
   - The ASCII hyphen ``-`` is in this category; in addition to its being part of ``->`` and ``|->``, this allows a subtraction operator ``x-y`` to be written without spaces. Therefore, unlike in Agda, the hyphen is not allowed in identifiers.
   
   - The backslash ``\`` is *not* in this category.  This is chosen with a view towards supporting TeX notations, so that commands like ``\alpha`` can be treated as a single token.

  This rule is intended to be a compromise, allowing the user to define plenty of infix operators that don't require spacing but also arbitrary unicode operators, while keeping the lexer rules simple and unchanging as new operators are defined.  However, feedback is welcome!

- A nonempty string such as ``⁽¹ᵉ³⁾`` consisting of Unicode superscript letter, digit, and hyphen characters, ``ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻ⁰¹²³⁴⁵⁶⁷⁸⁹⁻``, in between Unicode superscript parentheses, ``⁽`` and ``⁾``, is treated as a single token and applied as a "superscript" operator to whatever immediately precedes it.  This is used for generic degeneracies in :ref:`Observational higher dimensions`.  It binds more tightly than anything (tightness of "ω+1"), including function application, so that ``f⁽ᵉ⁾ x`` means ``(f⁽ᵉ⁾) x`` and ``f x⁽ᵉ⁾`` means ``f (x⁽ᵉ⁾)``.  In addition, a double caret ``^^`` followed by a nonempty string of the corresponding ASCII characters ``abcdefghijklmnopqrstuvwxyz0123456789-`` (no internal spaces!) in between ordinary parentheses ``(`` and ``)`` has exactly the same meaning with the same tightness: ``f^^(e) x`` means the same as ``f⁽ᵉ⁾ x``.  (Unicode subscript characters are not treated specially; thus they may appear freely in identifiers or symbols, as may unicode superscripts not involving any parentheses.  Single carets can be used as ordinary ASCII operators.)

- If the character ``#`` is immediately followed by a string that would be an identifier, they are lexed together as a modal :ref:`key <Keys>`.


Identifiers
-----------

An *atomic identifier* can be any string of non-whitespace characters, other than those mentioned above as special, not containing any periods, not starting with an underscore, does not consist entirely of digits, and is not a reserved word.  Currently the reserved words are

.. code-block:: none
   
   and axiom codata data def display echo end export import chdir in let match
   notation option quit rec return section show sig solve synth undo

An *identifier* consists of one or more atomic identifiers joined by periods.  Variable names must be atomic identifiers, while constant names must be identifiers (internal periods denote :ref:`namespaces<Namespaces and sections>`).  In particular, (atomic) identifiers may *start* with a digit, such as for instance ``2Cat`` or ``2−Cat`` for the type of 2-categories.

In addition, enclosing guillemets ``«`` and ``»`` can be used to make an atomic identifier out of *any* sequence of characters at all, including spaces, periods, comment sequences, and special characters.  Thus, for instance, ``«a long string»`` is a single atomic identifier, and likewise ``«foo.bar»`` is a single *atomic* identifier (unlike ``foo.bar`` which is ``bar`` in namespace ``foo``).  Note that the guillemets in such cases are *part* of the identifier: thus for instance ``«foo»`` is a different identifier than ``foo``.  Guillemets can also be nested: ``«a«b»c»`` is a single atomic identifier.

Attributes
----------

The keywords ``sig``, ``data``, and ``codata`` that define new canonical types (:ref:`record types <Record types and tuples>`, :ref:`datatypes <Inductive datatypes and matching>`, and :ref:`codatatypes <Codatatypes and comatching>`, respectively) can be modified by *attributes*.  These are an experimental feature, particularly their syntax, and may change radically in the future.

The current syntax for defining a record type with an attribute is ``sig #(ATTR) ( … )``, and similarly for ``data`` and ``codata``.  Multiple attributes can be specified with multiple ``#(ATTR)`` groups.  Currently, attributes can only be set at the moment when a canonical type is defined; in the future it may be possible to alter them after the fact.

At present, the available attributes are the following:

1. Attributes of record type related to :ref:`Eta-expansion and opacity`.

2. ``variables``, which specifies default variable names for a type (see :ref:`Default names`).

Shadowing and renaming
----------------------

When a local variable is bound, such as inside an abstraction ``x ↦ …``, it hides or "shadows" any previously defined variable of the same name.  A variable that is shadowed is "out of scope" and cannot be referred to in the region where it is shadowed.  For instance, inside ``x ↦ x ↦ …`` the outer ``x`` is shadowed and cannot be referred to.

A local variable also shadows any defined constant with the same name.  In this case, it is possible to refer to the constant anyway by prefixing it with ``_root_.``  In general, an identifier ``_root_.A`` skips past all local variables, and refers to whatever the identifier ``A`` would refer to if there were no local variables in scope.  (This can't conflict with any other name, since atomic identifiers can't start with an underscore.)

A shadowed variable still exists, however, and reduction can cause it to appear in the region where it was shadowed even though it couldn't originally have been referred to there.  For instance, in evaluating the redex

.. code-block:: none

   (x ↦ ((y x ↦ y) : A → B → A) x)

the shadowed outer variable ``x`` is substituted for the variable ``y``, and therefore must appear in the body of the abstraction over the inner ``x`` which shadows it.  Thus, one or the other of these variables must be renamed in order to print this result.

The first rule is that when printing a *term*, the *shadowing* variable is renamed, along with all of its uses, by adding primes to make it unique.  Thus the above term prints as

.. code-block:: none

   x x′ ↦ x

with the inner ``x`` renamed to ``x′`` so that it no longer shadows the outer ``x``.  This is also the case if a variable shadows a defined constant that appears in the term.  For instance, if ``x`` is an axiom of type ``A``, then ``((y x ↦ y) : A → B → A) x`` prints as ``x′ ↦ x``.

On the other hand, when printing a *context* such as the context of a :ref:`hole <Interactive proof>`, it is important not to rename variables that are still in scope in the hole, since you will need to use them when filling the hole.  In this case, it is the *shadowed* variable that is renamed for printing.  The new name for that variable is still not in scope and can't be referred to in the term, but it's used for printing the types and values of other terms or of the hole itself.  For instance, the context of the hole in 

.. code-block:: none

   (x ↦ ((y x ↦ ?) : A → B → A) x)

is printed as

.. code-block:: none

   x′ : A (not in scope)
   y : A
   x : A

with the inner ``x`` retaining its name and the outer shadowed one being renamed.  A shadowed *constant* is "renamed" by prefixing it with ``_root_``, which as noted above skips past all local variables to the global context of constants (so in this case the renamed version can be referred to in the scope).


Default names
-------------

Sometimes, when printing terms, Narya needs to generate a name for variables that the user has left unnamed.  For instance, this happens when displaying the context of a :ref:`hole<Holes>` inside an unnamed abstraction such as ``_ ↦ ?``.  It also happens when printing the :ref:`higher-dimensional version<Id of function types>` of a non-dependent function type such as ``Id (A → B) f g``.

To deal with cases like this, Narya maintains a list of "default variable names", and whenever it needs such a name it looks through that list until it finds one that hasn't been used in the current context.  If all of them have been used, it goes back to the beginning and tries them all with a single prime ``′``, and so on through ``″``, ``‴``, and so on.  The default list of default variable names is

.. code-block:: none

   𝑥 𝑦 𝑧 𝑤 𝑢 𝑣

Here ``𝑥`` is the unicode character MATHEMATICAL ITALIC SMALL X, and so on.  These are chosen because *x*, *y*, and so on are common "neutral" variable names in mathematics, while their unicode italic versions are not commonly used in coding.  However, you can change the default variable names with the command-line flag ``-variables``, which takes a comma-separated list of variable names, such as ``-variables 𝑎,𝑏,𝑐`` if you prefer the beginning of the alphabet, or ``-variables 𝓍,𝓎,𝓏`` if you prefer a different font.  You can also change them at runtime in interactive mode with the command ``display variables ≔ 𝑎,𝑏,𝑐`` (see :ref:`Display`), or the Emacs command ``C-c C-d C-v`` in ProofGeneral.

In addition, you can associate a separate list of default variable names to a particular canonical type, which will be used for unnamed variables belonging to that type.  This is done with the ``variables`` :ref:`attribute <Attributes>` when defining the type, which must be followed by either ``≔`` or ``⩲`` (or their ASCII variants ``:=`` and ``+=``) and a comma-separated list of variables, for example:

.. code-block:: none

   def ℕ : Type ≔ data #(variables ≔ n,m,k) [ zero. | suc. (_ : ℕ) ]
   def prod (A B : Type) : Type ≔ sig #(variables ⩲ u,v) (fst : A, snd : B)
   def Stream (A : Type) : Type ≔ codata #(variables ≔ s) [ x .head : A | x .tail : Stream A ]

When generating a name for an unnamed variable, the names associated to its type, if any, are tried first.  These names also apply to variables of a :ref:`higher-dimensional version <Observational higher dimensions>` of the type, such as the boundary variables of ``Id (ℕ → ℕ) f g``, and to the variables of the abstractions and matches proposed by the interactive ``split`` command (see :ref:`Splitting in holes`).

The two possible separators in the attribute control what happens when the type-specific names run out.  The separator ``≔`` (or ``:=``) means that the type-specific names *replace* the global default names: if all of them are taken, Narya tries them again with primes (``n′``, ``m′``, and so on) rather than falling back to the global defaults.  The separator ``⩲`` (or ``+=``) means instead that the type-specific names are *prepended* to the global default names, which are therefore used as a fallback before resorting to primes.
