Top level interface
===================


Command-line flags
------------------

The Narya executable accepts at least the following command-line flags.

Execution behavior
^^^^^^^^^^^^^^^^^^

- ``-interactive`` or ``-i``: Enter interactive mode (see :ref:`Execution`)
- ``-exec STRING`` or ``-e STRING``: Execute a string argument (see :ref:`Execution`)
- ``-source-only``: Load all files from source, ignoring any compiled versions
- ``-no-write-compiled``: Don't write compiled versions of files loaded from source

Formatting output
^^^^^^^^^^^^^^^^^

- ``-verbose`` or ``-v``: Show verbose messages
- ``-unicode`` and ``-ascii``: Display and reformat code using Unicode (default) or ASCII
- ``-no-reformat``: Do not automatically reformat source files (see :ref:`Code formatter`)
- ``-show-implicits``: Display implicit arguments, such as boundaries of functions and types (see :ref:`Implicit boundaries`)
- ``-hide-implicits``: Hide implicit arguments (default)
- ``-show-unique-keys``: Display keys that are the unique one between their endpoints (see :ref:`Keys`)
- ``-hide-unique-keys``: Hide keys that are the unique one between their endpoints (default)
- ``-show-notations``: Display constants and constructors using their user-defined notations (default; see :ref:`Mixfix notations`)
- ``-hide-notations``: Display constants and constructors by name, ignoring their notations
- ``-variables X,Y,Z``: Set the default variable names (see :ref:`Default names`)
- ``-display-size N``: Truncate displayed terms at around ``N`` subterms (default 2000), or never if ``N=∞`` (see :ref:`Display`)

Type theory flags (deprecated)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

The type theory that Narya implements should be chosen with :ref:`option commands<Option>` in source files, not on the command line.  The following older flags still work, but Narya emits a deprecation warning if any of them are given.

- ``-parametric``: Parametricity rather than higher observational type theory
- ``-direction X,Y,Z``: Set the letter and names of the direction of parametricity
- ``-arity N``: Set the arity of parametricity to ``N`` (0 ≤ N ≤ 9)
- ``-internal`` and ``-external``: Set whether parametricity is internal or external
- ``-THEORY``: Select a mode theory, with the words of its name joined by hyphens, e.g. ``-spatial`` or ``-composable-functors``.  The discrete version of a mode theory is selected by a separate flag such as ``-discrete-spatial``.
- ``-modes X,Y,Z``, ``-modalities X,Y,Z``, and ``-modalcells X,Y,Z``: Rename the modes, modalities, and modal cells
- ``-dtt``: Equivalent to ``-parametric -arity 1 -direction d -external -discrete-tconn``

For instance, instead of ``-parametric -direction p,rel,Br -arity 1 -discrete-spatial`` you should write

.. code-block:: none

   option parametric p (rel, Br) ≔ 1
   option modal ≔ spatial (discrete ≔ p)

There are no flags for setting the :ref:`transparency<Windowed matches>` of a modality; this can only be done with an ``option`` command.  If you do use these flags, then they must not conflict with the ``option`` commands in any file, as described under :ref:`Agreement of options`.

Execution
---------

When the Narya executable is run, it loads all the files given on its command line and any strings supplied on the command line with ``-e``.  As usual, the special filename ``-`` refers to standard input.  Files and strings are loaded in the order they are given on the command line; all files must have the extension ``.ny``.  Lastly, if ``-i`` was given anywhere on the command line, Narya enters interactive mode.

In interactive mode, commands typed by the user are executed as they are entered.  Since many commands span multiple lines, Narya waits for a blank line before parsing and executing the command(s) being entered.  Make sure to enter a blank line before starting a new command; interactive commands must be entered and executed one at a time.  The result of the command is printed (more verbosely than is usual when loading a file) and then the user can enter more commands.  Type Control+D to exit interactive mode, or enter the command ``quit``.  In addition, in interactive mode you can enter a term instead of a command, and Narya will assume you mean to :ref:`echo<Echo/Synth/About>` it.


Commands
------------

In a file, conventionally each command begins on a new line, but this is not technically necessary since each command begins with a keyword that has no other meaning.  (Similarly, a command-line ``-e`` string may contain multiple commands as long as whitespace separates them.)  Indentation is not significant, but there is a built-in :ref:`code formatter` that is on by default, enforcing a uniform indentation style.  The available commands in a file or ``-e`` string are the following.

Option
^^^^^^

.. code-block:: none

   option parametric LETTER [(NAME, NAME, NAME)] ≔ ARITY [(internal)]
   option parametric LETTER [(NAME, NAME, NAME)] ≔ ARITY (external)
   option modal ≔ THEORY [(CLAUSE, CLAUSE, …)]
   option dtt

Choose the type theory that Narya implements.  Such commands must come at the beginning of a file, before any other commands (but comments can precede them), since the type theory can't change partway through a run.

- ``option parametric`` selects :ref:`Parametricity`, instead of the default :ref:`Higher Observational Type Theory`.  The ``LETTER`` and ``NAME`` s are discussed under :ref:`Names for parametricity`, the ``ARITY`` under :ref:`Varying the arity of parametricity`, and ``external`` under :ref:`External parametricity`; ``internal`` is the default.

- ``option modal`` selects one of the mode theories in the :ref:`List of mode theories`, instead of the default trivial one.  The name of a theory can consist of several words, such as ``composable functors``.  Each ``CLAUSE`` is one of the following.  (The transparency clause can be repeated for different modalities.)

  - ``discrete ≔ LETTER``: use the :ref:`discrete version<Modal parametric discreteness>` of the theory, relative to the direction of parametricity denoted by ``LETTER``.
  - ``modes ≔ NAME NAME …``: rename the :ref:`modes<Modes>`.
  - ``modalities ≔ NAME NAME …``: rename the :ref:`modalities<Modalities>`.
  - ``modalcells ≔ NAME NAME …``: rename the :ref:`modal cells<Modal cells>`.
  - ``transparent MODALITY ≔ TRANSPARENCY``: set the :ref:`transparency<Windowed matches>` of a generating modality, which is one of ``none``, ``singleton``, ``nonrecursive``, ``finitary``, or ``any``.

- ``option dtt`` selects :ref:`Displayed type theory`.  It is an abbreviation for

  .. code-block:: none

     option parametric d ≔ 1 (external)
     option modal ≔ tconn (discrete ≔ d)

For instance, a file could begin with

.. code-block:: none

   option parametric p (rel, Br) ≔ 2
   option modal ≔ adjunction (discrete ≔ p, modalities ≔ disc pts, transparent pts ≔ nonrecursive)

Not all combinations of options are compatible: for instance, some mode theories restrict the arity, or don't allow external parametricity.  All the options are checked together once they have all been read, so the order of the ``option`` commands doesn't matter.

The ``option`` commands choose the type theory, and are unrelated to the :ref:`display settings<Display>`, which affect only how output is printed and can be changed at any time.

Agreement of options
""""""""""""""""""""

There can be only one type theory in a single run of Narya, so everything loaded in that run must agree about it.  What this means depends on where the options are specified:

- A *file* always specifies the type theory *completely*.  That is, a file with no ``option parametric`` command asserts that it uses higher observational type theory, and a file with no ``option modal`` command asserts that it uses the trivial mode theory.  Thus the meaning of a file doesn't depend on how Narya was invoked, and a file can only be imported by files that specify exactly the same options.  In particular, ``option`` commands are not inherited through ``import``: every file of a development must contain them.

- Command-line ``-e`` strings, standard input (``-``), and commands entered in interactive mode specify only the options that they mention, and accept whatever is already in force for the others.  So after loading a file you don't need to repeat its options:

  .. code-block:: none

     narya file.ny -e 'echo foo'

  while if there is no file, you can put the options at the beginning of the first string:

  .. code-block:: none

     narya -e 'option parametric p (rel, Br) ≔ 2 axiom A : Type echo Br A'

  or, in interactive mode with no files or strings loaded, enter them before any other command.  The type theory is fixed as soon as the first file or string is loaded, or the first interactive command that depends on it is executed (that is, any command other than ``option``, ``chdir``, ``display``, ``show``, and ``undo``), with all options that have not been mentioned taking their default values.  In particular, if you use several ``-e`` strings, all the options must be in the first one.  In interactive mode, you can ``undo`` an ``option`` command and give a different one as long as the type theory has not been fixed yet; after that, if you undo back past it you can only give the same one again, and you must restart Narya to change it.

- The deprecated :ref:`command-line flags<Type theory flags (deprecated)>` likewise specify only the options that they mention.  But since a file specifies all the options, flags can only agree or conflict with it, not add to it.

If any of these disagree, Narya reports an error listing the options that differ.

Def
^^^

.. code-block:: none

   def NAME [PARAMS] [: TYPE] ≔ TERM [and ...]

Define a global constant called ``NAME`` having type ``TYPE`` and value ``TERM``.  Thus ``NAME`` must be a valid identifier (see :ref:`Identifiers`), while ``TYPE`` must parse and typecheck as a type, and ``TERM`` must parse and typecheck at type ``TYPE``.  If ``TYPE`` is omitted, then ``TERM`` must synthesize a type (see :ref:`synth<Echo/Synth/About>`).  In addition, if ``TYPE`` is specified, then ``TERM`` can also be a case tree or canonical type declaration (see :ref:`canonical types<Canonical types defined by case trees>`).

The optional ``PARAMS`` is a list of parameters of the form ``(x : PTY)``, or more generally ``(x y z : PTY)``, with the effect that the actual type of the constant ``NAME`` is the iterated function-type with these parameters as domain and ``TYPE`` (or the synthesized type of ``TERM``) as codomain, and its value is the λ-abstraction of ``TERM`` over them.  That is, ``def foo (x:A) : B ≔ M`` is equivalent to ``def foo : A → B ≔ x ↦ M``.

A family of constants can be defined mutually by using the ``and`` keyword to introduce the second and later ones (see :ref:`mutual definitions<Mutual definitions>`).

If ``NAME`` already has a definition that will be exported from the current scope, a warning about redefinition is emitted.

Axiom
^^^^^

.. code-block:: none

   axiom NAME [PARAMS] : TYPE

Assert a global constant called ``NAME`` having type ``TYPE``, without any definition (an axiom).  Parameters and names are treated as for ``def``.

Echo/Synth/About
^^^^^^^^^^^^^^^^

.. code-block:: none

   echo TERM

Normalize ``TERM`` and print its value and its type to standard output.  Note that ``TERM`` must synthesize a type (see :ref:`Bidirectionality`); if it is a checking term you must ascribe it.  In interactive mode, if you enter a term instead of a command, Narya assumes you mean to ``echo`` that term.

.. code-block:: none

   synth TERM

Like ``echo``, but does not normalize the term, only computes its type.

.. code-block:: none

   about TERM

Like ``echo``, but after normalizing ``TERM``, display its definition rather than its value.  In particular, since functions do not evaluate until applied to arguments, if ``TERM`` is just the name of a function ``f``, then ``echo f`` will simply return ``f`` back again, while ``about f`` will display the *definition* of ``f``.  See :ref:`Eta-conversion and case trees` for further discussion, and :ref:`Matching and case trees` for one exception.


Notation
^^^^^^^^

.. code-block:: none

   notation [(TIGHTNESS)] […] PATTERN […] ≔ HEAD ARGUMENTS

Declare a new mixfix notation; see :ref:`Mixfix notations`.


Import/export
^^^^^^^^^^^^^

.. code-block:: none

    import "FILE"
    import "FILE" | MOD
  
Add the extension ``.ny`` to the double-quoted string ``FILE`` and import the file at that location (either absolute or relative to the location of the current file), with the optional modifier ``MOD`` applied to its namespace (see :ref:`Imports and scoping`).  The disk file *must* have the ``.ny`` extension, whereas the string given to ``import`` must *not* have it; this is because in the future the string given to ``import`` will be a more general "library identifier" in the `bantorra <https://redprl.org/bantorra/bantorra/index.html>`_ framework.

.. code-block:: none

    import NAME
    import NAME | MOD

Import the namespace rooted at ``NAME`` into the current top-level namespace, with the optional modifier ``MOD`` applied to it first.

.. code-block:: none

    export "FILE"
    export "FILE" | MOD
    export NAME
    export NAME | MOD
  
Same as above, but also export the new names to other files that import this one.

Sections
^^^^^^^^

.. code-block:: none

   section NAME ≔
   
Begin a section named ``NAME``, which must be a valid identifier.  All ordinary commands are valid inside a section (including other section commands).
   
.. code-block:: none

   end

End the section that was most recently opened and not yet closed.  All the constants that were in the export namespace of that section (i.e. those defined with ``def`` and ``axiom`` or imported from elsewhere with ``export``) are prefixed by the name of that section and merged into the previous namespace.  (See :ref:`Namespaces and sections`.)


Quit
^^^^

.. code-block:: none

   quit

Terminate execution of the current current file or command-line string, just as if the file or string had ended right there.  Execution then continues as usual with any file that imported the current one, with the next file or string on the command line, or with interactive mode if that was requested.  The command ``quit`` in interactive mode exits the program (you can also exit interactive mode by typing Control+D).

Interactive commands
--------------------

In interactive mode, the following additional commands are also available.  (However, they are mostly intended for use by the :ref:`ProofGeneral mode`.)

Show hole(s)
^^^^^^^^^^^^

.. code-block:: none

    show hole HOLE
    show holes

Display the context and type of a specific open hole number ``HOLE``, or of all the open holes (see :ref:`Interactive proof`).

Solve/Split
^^^^^^^^^^^

.. code-block:: none

   solve HOLE ≔ TERM
   split HOLE ≔ TERM

Fill hole number ``HOLE`` with the term ``TERM`` or a split deduced from ``TERM`` and/or its type (see :ref:`Interactive proof`).

Undo
^^^^

.. code-block:: none

   undo N

Undo the last ``N`` commands that modify the global state, rewinding to a previous situation.  This includes all commands except ``echo``, ``synth``, ``about``, ``show``, ``solve``, ``split``, ``display``, and ``chdir``: those commands are skipped over when undoing.  (Of course ``solve`` does modify the global state, but it is not undoable because it doesn't affect the "processed position" in ProofGeneral; it exists "outside the timestream".)  The command ``undo`` itself is also not "undoable" and there is no "redo": after a command is undone, it is lost permanently from Narya's memory (although you can press Up-arrow or Meta+P to find it in the interactive history and re-execute it).  Following an ``undo`` with another ``undo`` will just undo additional commands: ``undo 1`` followed by ``undo 1`` is the same as ``undo 2``.

Display
^^^^^^^

.. code-block:: none

   display NAME ≔ VALUE

Set one of the display settings (that are also set by command-line flags).  These affect only how terms are displayed; to choose the type theory, see :ref:`Option`.  The possible display settings are:
   
.. code-block:: none

    display chars ≔ unicode
    display chars ≔ ascii
    display chars ≔ toggle

Some non-ASCII unicode characters have special meaning to Narya, but most of them also have ASCII equivalents, for instance ``→`` is equivalent to ``->``.  This setting controls whether unicode or ASCII characters are used when displaying terms; see :ref:`Tokens` for more information about character display.
    
.. code-block:: none

    display implicits ≔ on
    display implicits ≔ off
    display implicits ≔ toggle

See :ref:`Implicit boundaries` for more information about implicit boundaries of functions and types.

.. code-block:: none

    display unique keys ≔ on
    display unique keys ≔ off
    display unique keys ≔ toggle

See :ref:`Keys` for more information about unique keys.

.. code-block:: none

    display notations ≔ on
    display notations ≔ off
    display notations ≔ toggle

Whether to display constants and constructors using the notations that have been associated to them (see :ref:`Mixfix notations`), or always by name in ordinary prefix form.  This affects only display: the notations remain available for parsing.  Built-in syntax, such as numerals, is not affected.

.. code-block:: none

    display let ≔ names
    display let ≔ environments
    display let ≔ definitions
    display let ≔ cycle

See :ref:`Matches in terms and case trees` for more information about the display of local definitions and holes.

.. code-block:: none

    display degeneracy names ≔ N

See :ref:`Symmetries and degeneracies` for more information about degeneracy names.

.. code-block:: none

    display variables ≔ X,Y,Z

See :ref:`Default names` for more information about default variable names.

.. code-block:: none

    display size ≔ N
    display size ≔ ∞

This setting limits how large a displayed term can be, whether in an error message, the output of ``echo``, or the context and type of a hole.  A term with more than about ``N`` subterms is displayed only to a limited depth of subterm nesting, with omitted subterms shown as ``⋯`` (or ``....`` in ASCII).  A truncated term can't be copied into input, so if you need to do that, increase the display size and re-display it.  The default display size is 2000, and ``∞`` (or ``infinity``) means no limit.


Chdir
^^^^^

.. code-block:: none

   chdir "DIR"

Change the current directory to ``DIR``.  Subsequent ``import`` commands will load files from this directory.


ProofGeneral mode
-----------------

`ProofGeneral <https://proofgeneral.github.io/>`_ is a generic development environment designed for proof assistants that runs inside the text editor Emacs.  Proof General is perhaps best known for its use with `Rocq <https://rocq-prover.org/>`_.  Narya comes with a basic ProofGeneral mode.  Narya does not yet have a true interactive *proof* mode, which ProofGeneral is designed for, but it is still useful for progressive processing of commands in a file.  In addition, the Narya ProofGeneral mode is enhanced with commands for creating, inspecting, and filling holes, similar to Agda's Emacs mode.

Introduction to Emacs
^^^^^^^^^^^^^^^^^^^^^

Emacs is a very powerful and idiosyncratic editor.  In particular, it has many shortcut key commands that can do a whole lot, but it can be hard to learn them all, especially because the key commands for common operations are often different from those used by all other programs.  (I believe this is due to a sort of "early adopter syndrome": Emacs is older than the convention that, for instance, control+C means copy and control+V means paste, and by the time those conventions were established, it was too late to change Emacs.)

Here are a few of the most important key commands for using Emacs, written using the Emacs convention that ``C-a`` means hold down the Control key and press ``a``, then release both.  Similarly, the prefix ``M`` means Meta (usually the same as "Alt") and ``S`` means Shift, while ``C-M-a`` means hold down both Control and Meta and press ``a``, then release them all.  (See the `Emacs manual <https://www.gnu.org/software/emacs/manual/html_node/emacs/User-Input.html>`_.)

- ``C-w``: Cut the highlighted region
- ``C-k``: Cut the current line ("kill")
- ``M-w``: Copy the highlighted region
- ``C-y``: Paste ("yank")
- ``C-/``: Undo
- ``C-S-/`` (a.k.a. ``C-?``): Redo
- ``ESC ESC ESC``: Abort current mode or operation.  If Emacs ever gets stuck in a weird state, use this command.
- ``C-x C-f``: Open ("find") a file
- ``C-x C-s``: Save current file
- ``C-x C-c``: Quit Emacs
- ``C-s``: Search forward
- ``C-r``: Search backward

All of these commands should also be available in the menu bar at the top of the screen in the ``File`` and ``Edit`` menus, with their key shortcuts listed for reference.

Fortunately (unless you are a :ref:`Vim user <For Vim users>`), the usual arrow keys, as well as "Home", "End", "PageUp", etc. work for moving around in Emacs.  In addition, they have equivalent control-key sequences, which can be faster (once you get used to them) as they don't require moving your fingers away from the keyboard:

- ``C-f``: Move forward one character (same as ``Right``)
- ``C-b``: Move backward one character (same as ``Left``)
- ``C-n``: Move down one line (same as ``Down``)
- ``C-p``: Move up one line (same as ``Up``)
- ``C-a``: Move to the beginning of the line (same as ``Home``)
- ``C-e``: Move to the end of the line (same as ``End``)
- ``M-<`` (i.e. ``M-S-,``): Move to the beginning of the file (same as ``C-Home``)
- ``M->`` (i.e. ``M-S-.``): Move to the end of the file (same as ``C-End``)

A number of Emacs commands will prompt you for input in the line at the very bottom of the Emacs window, which Emacs calls the "minibuffer".  (Informational messages are also displayed there.)  It's good to get in the habit of paying attention to what's shown in the minibuffer, so that in particular you'll notice when a command is prompting you.

Confusingly, if you're currently being prompted for input in the minibuffer, Emacs allows you to click on the main window and continue viewing or editing the document while the incomplete prompt remains in the minibuffer, then click back in the minibuffer and respond to the prompt.  This can actually be useful, e.g. if you're solving a hole and being prompted for a term, you can copy terms from your code or the ProofGeneral output windows and paste it into the prompt.  However, it's also easy to accidentally get into this state.  It normally doesn't cause problems, but if you notice a prompt waiting for you in the minibuffer and you don't know where it came from, you can make it go away with ``ESC ESC ESC``.  It will also go away if you try to run another command that tries to use the minibuffer, although that will also prevent the second command from running and you'll have to do it again.

If you're going to be doing any substantial amount of coding in ProofGeneral (or Emacs more generally), I *highly* recommend the following:

1. Change your keyboard layout so that the ``Control`` key is immediately to the left of the ``a`` key.  This is likely to immeasurably reduce your frustration with the Emacs key sequences.  Instructions can be found under :ref:`Installing Emacs`.

2. Work through the Emacs tutorial.  The best way to do this is inside of Emacs, so you can easily do its exercises: open Emacs and type ``C-h t``.


Basic usage
^^^^^^^^^^^

Once Narya's ProofGeneral mode is installed either :ref:`automatically<Automatic ProofGeneral installation>` or :ref:`manually<Manual ProofGeneral installation>`, it should start automatically when you open a file with the ``.ny`` extension.  When ProofGeneral mode is active, there is some initial segment of the buffer (which starts out empty) that has been processed (sent to Narya) and is highlighted with a background color (usually blue).  The unprocessed part of the buffer can be freely edited, and as you complete new commands you can process them as well one by one.  You can also undo or "retract" processed commands, removing them from the processed region.  If you edit any part of the processed region (except for editing inside an existing comment, or :ref:`filling a hole<solving holes>` with ``C-c C-SPC``), it will automatically be retracted (using Narya's ``undo`` command) up to the point where you are editing.

In addition to the main window displaying your source file, there will normally be two other windows in split-screen labeled "goals" and "response" (although this can be customized with the Emacs variables ``proof-three-window-enable`` and ``proof-three-window-mode-policy``).  The "response" window displays Narya's informational and error messages.  The "goals" window displays the contexts and types of holes whenever relevant.

Key commands
^^^^^^^^^^^^

The most useful ProofGeneral key commands for Narya are the following.

- ``C-c C-n`` : Process the next unprocessed command.  Since Narya has no command-terminating string, the "next command" is interpreted as continuing until the following command keyword or until the end of the buffer.  This means that if you've written a complete command but there is garbage following it, in order to process the command you'll need to either comment out the garbage or insert at least the beginning of another command in between (such as ``quit``) so that ProofGeneral can find the end of the command you want to process.
- ``C-c C-u`` : Retract the last processed command.
- ``C-c RET`` : Move the processed/unprocessed boundary to (approximately) the current cursor location, processing or retracting as necessary.
- ``C-c C-b`` : Process the entire buffer.
- ``C-c C-r`` : Retract the entire buffer.
- ``C-c C-.`` : Move the cursor to the end of the processed region.
- ``C-M-a`` : Move the cursor to the beginning of the command it is inside.
- ``C-M-e`` : Move the cursor to the end of the command it is inside.
- ``C-c C-v`` : Read a "state-preserving" command from the minibuffer and execute it, displaying its output in the result buffer.  Currently the only state-preserving commands are ``echo``, ``synth``, ``about``, ``show``, and ``display``.
- ``C-c C-c`` : Interrupt Narya if a command is taking too long.  Narya attempts to recover, but its state may be unreliable afterwards.
- ``C-c C-x`` : Retract the buffer and kill the Narya subprocess.
- ``M-;`` : Insert a comment, remove a comment, or comment out a region.  This is a standard Emacs command, but is customized to use line comments on code lines and block comments elsewhere.

As noted above, Narya's ProofGeneral mode is enhanced to deal with open holes (see :ref:`Interactive proof`).  Whenever a hole is created by processing a command, the location of the hole is highlighted in ``narya-hole-face`` (which you can customize).  These highlights are removed when hole-creating commands are retracted.

Narya's ProofGeneral mode also defines the following additional key commands.

- ``C-c ;`` : Read a term from the minibuffer and normalize it with ``echo``, perhaps in the context of the current hole.
- ``C-c :`` : Read a term from the minibuffer and synthesize its type with ``synth``, perhaps in the context of the current hole.
- ``C-c C-a`` : Read a term from the minibuffer and display its definition with ``about``, perhaps in the context of the current hole.
- ``C-c C-?`` : Show the contexts and types of all open holes, with ``show holes``.
- ``C-c C-,`` : Show the context and type of the hole under point, like ``show hole`` except that you don't need to know the hole number.
- ``C-c C-j`` : Move the cursor to the position of the next open hole.
- ``C-c C-k`` : Move the cursor to the position of the previous open hole.
- ``C-c C-SPC`` : Fill the hole under point with a specified term, without retracting any code.
- ``C-c C-y`` : Split in the hole under point based on its type.
- ``C-c C-d C-u``: Toggle display of unicode characters.
- ``C-c C-d C-i``: Toggle display of implicit arguments.
- ``C-c C-d C-k``: Toggle display of unique keys.
- ``C-c C-d C-n``: Toggle display of user notations.
- ``C-c C-d C-l``: Cycle the display of local definitions and holes between names, environments, and definitions.
- ``C-c C-d C-v``: Set the default variable names.
- ``C-c C-d C-d``: Set the dimension up to which degeneracies are displayed with names.

For Agda users
^^^^^^^^^^^^^^
 
Agda users should beware: while a few of Narya's key commands are chosen to match those of Agda, many of the key sequences used by Agda have already been defined in ProofGeneral to mean something else (notable examples are ``C-c C-n`` and ``C-c C-b`` and ``C-c C-.``), leading Narya to choose different ones.

Here are the key commands that are basically the same in Narya and Agda:

- ``C-c C-,``: Show the context and goal type of a hole.  The cursor must be over the hole.
- ``C-c C-SPC``: Solve a hole.  You'll be prompted in the minibuffer for the term to solve it with.  Again, the cursor must be over the hole.
- ``C-c C-?``: Display the context and goal type of all open holes.

And here is a mapping of Agda keybindings to approximately comparable Narya ones.

- Instead of ``C-c C-l``, you can use ``C-c C-b`` (process the whole buffer).  However, you may not want to do this: in ProofGeneral it's often better to only process the buffer up until the point of the few definitions you're working on right now, using ``C-c C-RET`` (process buffer up to the cursor) and ``C-c C-n`` (process one more command).
- Instead of ``C-c C-f``, use ``C-c C-j`` (move to the next hole).
- Instead of ``C-c C-b``, use ``C-c C-k`` (move to the previous hole).
- Instead of ``C-c C-n``, use ``C-c ;`` (normalize a term; in hole context if the cursor is over a hole).
- Instead of ``C-c C-d``, use ``C-c :`` (synthesize a term; in hole context if the cursor is over a hole).
- Instead of ``C-c C-.``, use ``C-c :``  (synthesize a term) and ``C-c C-,`` (display hole context).
- Instead of ``C-c C-r``, use ``C-c C-y`` (split in a hole).
- Instead of ``C-c C-c``, use ``C-c C-y`` (split in a hole).
- Instead of ``C-c C-x C-q``, use ``C-c C-x`` (quit Narya subprocess).
- Instead of ``C-c C-x C-a``, use ``C-c C-c`` (interrupt a command).
 
If there is significant demand, we could implement a configuration option that instead preferentially chooses Agda's key bindings, moving the conflicting ProofGeneral bindings to other key sequences.


Syntax highlighting
^^^^^^^^^^^^^^^^^^^

Narya's ProofGeneral mode uses Emacs' font-lock system for syntax highlighting.  This is only approximately correct as it uses simple regexps, but it's fairly good, and can highlight code that hasn't been processed yet and wouldn't even parse.  It uses the following Emacs "faces", which you may want to customize, particularly because some of them are not configured by default to have any noticable color.

- ``font-lock-keyword-face``: commands such as ``def`` and ``axiom``.
- ``font-lock-builtin-face``: keywords such as ``let`` and ``match``.
- ``font-lock-function-name-face``: names of constants currently being defined or assumed.
- ``font-lock-constant-face``: constructor names.
- ``font-lock-number-face``: numerals.  I suggest making this face look the same as ``font-lock-constant-face``, since numerals are just a shorthand for constructor sequences.
- ``font-lock-property-name-face``: field and method names.
- ``font-lock-variable-name-face``: variables currently being bound by abstractions, let-bindings, as parameters, in the domains of dependent function-types, etc.
- ``font-lock-bracket-face``: parentheses, brackets, and braces.  Note that this inherits by default from ``font-lock-punctuation-face``.
- ``font-lock-operator-face``: single-character operators like → and ASCII operators such as ``->``.

ProofGeneral also uses some of its own faces that you may want to customize, such as the following.

- ``proof-locked-face``: the background highlight of the processed region.

And Narya defines some of its own faces as well.

- ``narya-hole-face``: the background highlight of open holes.


Ctags
-----

If you followed the instructions for :ref:`Installing Ctags`, then you should be able to use Emacs's built-in commands for finding and jumping to definitions in and between Narya source files.  The full documentation can be found in the `Emacs manual <https://www.gnu.org/software/emacs/manual/html_node/emacs/Find-Identifiers.html>`_, but here is a summary of the most useful commands:

- ``M-.`` : Show the definition of the identifier under the cursor.
- ``C-u M-.`` : Prompts for any identifier and shows its definition.
- ``M-,`` : After ``M-.``, go back to the original location.
- ``C-M-,`` : After ``M-,``, go back to the definition location again.
- ``C-M-.`` : Search for an identifier matching a pattern.
- ``M-?`` : Find all uses of an identifier in any file in the current project.
- ``M-x tags-search`` : Search for a regular expression through all the files in the current project.
- ``M-x tags-query-replace`` : Search for and replace a regular expression through all the files in the current project.

Ctags is implemented with simple regular expressions, which works fairly well but has certain limitations.  It does understand comments, so ``M-.`` will not find commented-out definitions, nor will ``M-?`` find commented-out uses.  It also understands the ``quit`` command and ignores anything that appears after it in a source file.

However, Ctags doesn't understand Narya's :ref:`Import modifiers`.  Thus, if you have renamed an identifier with ``import``, ``M-.`` on that identifier won't be able to find its definition, and ``M-?`` on the original identifier will not find renamed usages.

Ctags has a limited understanding of Narya's :ref:`sections <Namespaces and sections>`.  A constant declared inside a section is saved to the tags file both with its *unqualified* name (the one given in its ``def`` or ``axiom`` command) and with its *fully qualified* name (the one obtained by prefixing its unqualified name with those of *all* the sections it appears inside).  Therefore, the definition can be found with ``M-.`` from both unqualified uses of an identifier (e.g. those appearing in the same section where it is defined) and fully-qualified uses (e.g. those appearing outside of all nested sections that it is defined in, such as in another file that imports the file it was defined in without any renaming).  However, it is not saved with any *partially* qualified names.  For instance, given the following Narya code:

.. code-block:: none

   section foo ≔
     section bar ≔
       def baz ≔ …
     end
   end

the definition ``baz`` can be found under the names ``baz`` and ``foo.bar.baz``,  but not ``bar.baz`` (which it would be referred to by inside the section ``foo`` but outside the section ``bar``).

Remember also that if your Emacs version is older than 30.1, so that ``etags-regen-mode`` is not available, you'll need to re-run the command ``etags`` in the root directory of your Narya project every time new definitions are added to an imported file in order for the above commands to find them.

Eventually we hope to implement a more sophisticated solution for finding definitions, but until then, Ctags can be very useful if you keep aware of these limitations.


Code formatter
--------------

Narya comes with an "opinionated code formatter" like `gofmt <https://go.dev/blog/gofmt>`_, `ocamlformat <https://github.com/ocaml-ppx/ocamlformat>`_, or `prettier <https://prettier.io/docs/why-prettier>`_.  In fact, the formatter is built into Narya, using the same parser and pretty-printer as the typechecker; so they should never get out of sync as the language changes.

There are currently two ways to use the formatter.  Firstly, every time you run Narya on a source file, it automatically reformats that file.  (It only reformats files supplied explictly on the command line, not other files loaded by these.)  If this resulted in any changes, it copies the original file to a backup file with a ``.bak.N`` extension; this is a temporary feature to ensure you can recover your code in case of bugs in the reformatter, and will probably go away once there is enough evidence that the reformatter is trustworthy.  (Please report any bugs in the reformatter, especially serious ones that change the meaning of the code, make it non-reparseable, lose comments, etc.!  Also, reformatting is supposed to be idempotent: if reformatting code twice without editing it in the middle makes any changes the second time, that is also a bug.)

Secondly, every time you process a command in ProofGeneral, or solve a hole in a previously processed command, that command is automatically reformatted.  If you retract the command, it remains reformatted.  To undo the reformatting, you can use Emacs' undo operation (``C-/``); this will also retract the command, if it is still in the processed region.

Processing an entire file in ProofGeneral does not have *exactly* the same reformatting effect as running Narya on it from the command line.  They should reformat individual commands in the same way, but the command-line reformatter also ensures that distinct commands are separated by single blank lines (suitably interpreted in the presence of comments).  ProofGeneral can't do this, as it doesn't even pass blank lines and comments between commands to the Narya subprocess.  However, most people already separate their commands by single blank lines, so this difference is not usually a serious issue.  If a file has been formatted by the command-line reformatter, processing it in Proof General should not *change* that formatting (if it does, please report a bug).

It is not currently possible to reformat code without typechecking it.  The presence of user-definable mixfix notations that can also be imported from other files means that any reformatter must be at least partially context-aware.  It would probably be possible to implement a reformatter that resolves user-defined notations without typechecking definitions, but this is not a high priority.

Currently there is only one configuration option for the code formatter: whether to print Unicode characters such as → or their ASCII equivalents such as ``->``.  This can be set on the command line with the flags ``-unicode`` and ``-ascii``, and in ProofGeneral with the state-preserving ``display`` command.  In accord with the goal of opinionated code formatters -- to eliminate time wasted by arguing about formatting, including formatter options -- I do not plan to add more configuration options; although I'll listen if you have a case to make for one.  Suggestions for improvements and changes to the standard formatting style are also welcome, although I can't promise to adopt them.

It is possible to turn off the code formatter.  Unsetting the Emacs customization variable ``narya-reformat-commands`` will turn off reformatting in ProofGeneral, and the command-line option ``-no-reformat`` will turn off reformatting of input files.  However, if you don't like the way Narya reformats your code, I would appreciate it if you give me feedback about this rather than (or, at least, in addition to) turning it off entirely.  If ``narya-reformat-commands`` is turned off, you can manually reformat a command in the processed region with ``C-M-q``.  (Reformatting unprocessed commands would be too error-prone, as noted above: Narya wouldn't be able to tell which notations are in scope.)


jsNarya
-------

jsNarya is a JavaScript version of Narya that runs in a browser.  Its functionality is limited to the equivalent of ``narya -e "STARTUP" -i``: you can specify a single startup "file" by copying and pasting it into a text box, and then you drop into interactive mode.  Also there is no real Unicode input-mode, although there is a palette of buttons that can be used to enter a number of common Unicode characters.  These limitations are not intrinsic; we just have not yet found or implemented an appropriate frontend for anything more complicated.

jsNarya does accept customization of the arity, direction name, and internality of parametricity for :ref:`Observational higher dimensions`.  This can be done with input elements on the page before starting the interactive mode, or with appropriately-named URL parameters, such as ``?arity=1&direction=p,rel,Br`` for unary :ref:`Parametricity`, or ``?dtt`` for :ref:`Displayed type theory`.  The startup code can also be specified in the URL with the ``?startup=`` parameter.

