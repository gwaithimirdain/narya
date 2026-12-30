The type theory in force is determined by the "option" command at the beginning of a
source file, rather than by command-line flags.  A file specifies a *complete* set of
options: the absence of a "parametric" setting asserts higher observational type theory
just as positively as its presence asserts parametricity, and the absence of a "modal"
setting asserts the trivial mode theory.  All the sources loaded in a single
run must therefore agree.  (For backwards compatibility, a file with no "option" command
can still inherit other options from the command-line flags or from the file importing
it, with a deprecation warning.)

A file declaring nothing gets the default theory.

  $ narya hott.ny
  refl a
    : Id A a a
  

A file declaring parametricity gets that instead.

  $ narya param.ny
  Br A
    : Type⁽ᵖ⁾ A A
  

Two files given on the command line must agree with each other.

  $ narya param.ny param2.ny
  Br A
    : Type⁽ᵖ⁾ A A
  

  $ narya param.ny hott.ny
  Br A
    : Type⁽ᵖ⁾ A A
  
   ￫ error[E2321]
   ￮ conflicting type theory options between file 'hott.ny' and the options already in force:
     directions ((none) vs. p)
  
  [1]

  $ narya hott.ny param.ny
  refl a
    : Id A a a
  
   ￫ error[E2321]
   ￭ $TESTCASE_ROOT/param.ny
   1 | option parametric p (rel, Br) ≔ 2
     ^ conflicting type theory options between file 'param.ny' and the options already in force:
       directions (p vs. (none))
  
  [1]

Setting the type theory on the command line is deprecated: the type theory is a property of
the code, so it belongs in the source.  The flags still work, and like an "option" command,
if any are given they specify a *complete* set of options, those they don't mention taking
their default values.  So they may agree with a file...

  $ narya -parametric -direction p,rel,Br param.ny
   ￫ warning[E0101]
   ￮ deprecated: type theory command line flags (-parametric -direction); use 'option' commands
  
  Br A
    : Type⁽ᵖ⁾ A A
  

  $ narya -parametric -arity 1 -direction d unary.ny
   ￫ warning[E0101]
   ￮ deprecated: type theory command line flags (-parametric -arity -direction); use 'option' commands
  
  A⁽ᵈ⁾
    : Type⁽ᵈ⁾ A
  

...or conflict with it, including by leaving something at its default value.  A file with no
"option" command inherits the options from the flags, with a deprecation warning.

  $ narya -parametric -direction p,rel,Br hott.ny
   ￫ warning[E0101]
   ￮ deprecated: type theory command line flags (-parametric -direction); use 'option' commands
  
   ￫ warning[E2326]
   ￮ deprecated: file 'hott.ny' inherits a parametric or modal type theory:
     give it an 'option' command
  
  refl a
    : Id A a a
  

  $ narya -parametric -direction p param.ny
   ￫ warning[E0101]
   ￮ deprecated: type theory command line flags (-parametric -direction); use 'option' commands
  
   ￫ error[E2321]
   ￭ $TESTCASE_ROOT/param.ny
   1 | option parametric p (rel, Br) ≔ 2
     ^ conflicting type theory options between file 'param.ny' and the command line:
       reflexivity names of direction p (rel,Br vs. (none))
  
  [1]

  $ narya -parametric -direction d unary.ny
   ￫ warning[E0101]
   ￮ deprecated: type theory command line flags (-parametric -direction); use 'option' commands
  
   ￫ error[E2321]
   ￭ $TESTCASE_ROOT/unary.ny
   1 | option parametric d ≔ 1
     ^ conflicting type theory options between file 'unary.ny' and the command line:
       arity of direction d (1 vs. 2)
  
  [1]

Flags describing a direction other than that of higher observational type theory require
-parametric, which adds that direction, and -parametric requires -direction to name it.

  $ narya -direction p,rel,Br -e 'axiom A : Type'
   ￫ warning[E0101]
   ￮ deprecated: type theory command line flags (-direction); use 'option' commands
  
   ￫ error[E2328]
   ￮ -direction requires -parametric
  
  [1]

  $ narya -parametric -e 'axiom A : Type'
   ￫ warning[E0101]
   ￮ deprecated: type theory command line flags (-parametric); use 'option' commands
  
   ￫ error[E2328]
   ￮ -parametric requires -direction, to name the direction of parametricity it adds
  
  [1]

  $ narya -arity 2 -internal -direction e,refl,Id,ap -e 'axiom A : Type'
   ￫ warning[E0101]
   ￮ deprecated: type theory command line flags (-arity -internal -direction); use 'option' commands
  


An imported file must agree with the file importing it.

  $ rm -f *.nyo

  $ narya importer.ny
  Br A
    : Type⁽ᵖ⁾ A A
  
  A
    : Type
  

The second time, the imported file is loaded from its compiled version, which records the
options it was compiled with.

  $ narya importer.ny
   ￫ warning[W2400]
   ￮ not re-executing echo/synth/show commands when loading compiled file $TESTCASE_ROOT/param.nyo
  
  A
    : Type
  

An imported file with no "option" command inherits the options of the file importing it,
with a deprecation warning, so here hott.ny is checked in the importer's theory.

  $ narya badimporter.ny
   ￫ warning[E2326]
   ￮ deprecated: file 'hott.ny' inherits a parametric or modal type theory:
     give it an 'option' command
  
  refl a
    : Id A a a
  

The deprecation warning is repeated when such a file is loaded from its compiled version,
since it would inherit the same options again if loaded from source.

  $ rm -f *.nyo

  $ narya inheritor.ny
   ￫ warning[E2326]
   ￮ deprecated: file 'noopts.ny' inherits a parametric or modal type theory:
     give it an 'option' command
  
  B
    : Type
  
  $ narya inheritor.ny
   ￫ warning[E2326]
   ￮ deprecated: file 'noopts.ny' inherits a parametric or modal type theory:
     give it an 'option' command
  
  B
    : Type
  

The whole set of options is validated at once, so the errors describe the configuration
rather than depending on the order the settings were written in.

  $ narya needsparam.ny
   ￫ error[E2322]
   ￭ $TESTCASE_ROOT/needsparam.ny
   1 | option modal ≔ tconn (discrete ≔ p) and parametric p ≔ 2
     ^ invalid type theory options:
       the discrete tconn mode theory requires arity 1
  
  [1]

An "option" command must come before any other command, since the type theory can't change
partway through a run.

  $ narya late.ny
   ￫ error[E2323]
   ￭ $TESTCASE_ROOT/late.ny
   3 | option parametric p ≔ 2
     ^ 'option' must precede any other command and be unique
  
  [1]

Several settings are joined with "and" in a single "option" command; there can't be two.

  $ narya twooptions.ny
   ￫ error[E2323]
   ￭ $TESTCASE_ROOT/twooptions.ny
   2 | option modal ≔ spatial
     ^ 'option' must precede any other command and be unique
  
  [1]

The reformatter puts each "and" on a new line, keeping comments.

  $ cat oneline.ny > oneline2.ny

  $ narya oneline2.ny
  Br A
    : Type⁽ᵖ⁾ A A
  

  $ cat oneline2.ny
  option parametric p (rel, Br) ≔ 2
  and modal ≔ spatial
  
  axiom A : Type
  
  echo A⁽ᵖ⁾

  $ cat comments.ny > comments2.ny

  $ narya comments2.ny
  Br A
    : Type⁽ᵖ⁾ A A
  

  $ cat comments2.ny
  option {` the direction `} parametric p (rel, Br) ≔ 2 {` after the first setting `}
  ` a line comment before and
  and {` after and `} modal ≔ spatial ` at the end
  
  axiom A : Type
  
  echo A⁽ᵖ⁾

  $ cp comments2.ny comments3.ny

  $ narya comments3.ny
  Br A
    : Type⁽ᵖ⁾ A A
  

  $ diff comments2.ny comments3.ny

The same goes for an "option" command adding several directions.

  $ cat multicomments.ny > multicomments2.ny

  $ narya multicomments2.ny
  Br A
    : Type⁽ᵖ⁾ A A
  

  $ cat multicomments2.ny
  option {` first `} parametric p {` letter `} (rel, Br) ≔ 2 ` line
  and {` and `} parametric d ≔ 1 (external) ` second
  and parametric c ≔ 0
  and modal ≔ tconn (discrete ≔ d {` disc `} )
  
  axiom A : Type
  
  echo A⁽ᵖ⁾

  $ cp multicomments2.ny multicomments3.ny

  $ narya multicomments3.ny
  Br A
    : Type⁽ᵖ⁾ A A
  

  $ diff multicomments2.ny multicomments3.ny

A command that fails after the "option" command doesn't affect the type theory.

  $ narya failfirst.ny
   ￫ error[E0300]
   ￭ $TESTCASE_ROOT/failfirst.ny
   3 | axiom B : C
     ^ unbound variable: C
  
  Br A
    : Type⁽ᵖ⁾ A A
  
  [1]

Commands that don't depend on the type theory can come before the "option" command.

  $ narya displayfirst.ny
  Br A
    : Type⁽ᵖ⁾ A A
  

A file can consist only of an "option" command, and then it fixes the type theory for the
rest of the run.

  $ narya onlyoptions.ny -e 'axiom A : Type echo Br A'
  Br A
    : Type⁽ᵖ⁾ A A
  

  $ narya onlyoptions.ny hott.ny
   ￫ error[E2321]
   ￮ conflicting type theory options between file 'hott.ny' and the options already in force:
     directions ((none) vs. p)
  
  [1]

An "option" command can add each direction of parametricity only once, and specify the mode
theory only once.

  $ narya selfconflict.ny
   ￫ error[E2320]
   ￭ $TESTCASE_ROOT/selfconflict.ny
   2 | and parametric p ≔ 2
     ^ invalid 'option parametric': duplicate direction p
  
  [1]

  $ narya -e 'option modal ≔ spatial and modal ≔ functor'
   ￫ error[E2324]
   ￭ command-line exec string
   1 | option modal ≔ spatial and modal ≔ functor
     ^ first clause
     ^ 'option' clause conflict
  
  [1]

The direction of higher observational type theory is always present, so an added direction
can't have its letter or its names, and it can't be discrete.

  $ narya -e 'option parametric e ≔ 2'
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option parametric e ≔ 2
     ^ invalid 'option parametric':
       direction e is that of higher observational type theory
  
  [1]

  $ narya -e 'option parametric p (refl) ≔ 2'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option parametric p (refl) ≔ 2
     ^ invalid type theory options:
       name refl of direction p is a name of higher observational type theory
  
  [1]

  $ narya -e 'option parametric p (rel, Br) ≔ 2 and parametric d (rel) ≔ 1'
   ￫ error[E2322]
   ￭ command-line exec string
   1 | option parametric p (rel, Br) ≔ 2 and parametric d (rel) ≔ 1
     ^ invalid type theory options: duplicate reflexivity name rel
  
  [1]

  $ narya -e 'option parametric p ≔ 2 and modal ≔ tconn (discrete ≔ e)'
   ￫ error[E2325]
   ￭ command-line exec string
   1 | option parametric p ≔ 2 and modal ≔ tconn (discrete ≔ e)
     ^ 'discrete' clause names direction e, which is that of higher observational type theory and can't be discrete
  
  [1]

Several directions can be added, in any order.

  $ narya -v -e 'option parametric p (rel, Br) ≔ 2 and parametric d ≔ 1 and parametric c ≔ 0 axiom A : Type echo Br A echo A⁽ᵈ⁾ echo A⁽ᶜ⁾ echo Id A'
   ￫ info[I0100]
   ￮ options set: parametric c ≔ 0, parametric d ≔ 1, parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
  Br A
    : Type⁽ᵖ⁾ A A
  
  A⁽ᵈ⁾
    : Type⁽ᵈ⁾ A
  
  A⁽ᶜ⁾
    : Type⁽ᶜ⁾ .
  
  Id A
    : Type⁽ᵉ⁾ A A
  

  $ narya -v -e 'option parametric d ≔ 1 and parametric p (rel, Br) ≔ 2 and modal ≔ tconn (discrete ≔ d) axiom A : Type echo Br A echo A⁽ᵈ⁾'
   ￫ info[I0100]
   ￮ options set: parametric d ≔ 1, parametric p (rel, Br) ≔ 2, modal ≔ tconn (discrete ≔ d)
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
  Br A
    : Type⁽ᵖ⁾ A A
  
  A⁽ᵈ⁾
    : Type⁽ᵈ⁾ A
  


Abbreviations expand to exactly the options they stand for.

  $ narya dttshort.ny
  A⁽ᵈ⁾
    : Type⁽ᵈ⁾ A
  

  $ narya dttlong.ny
  A⁽ᵈ⁾
    : Type⁽ᵈ⁾ A
  

Similarly, "guarded" is short for the strongly guarded mode theory.

  $ narya guardedshort.ny
  previous
    : (A :◀| Timed) (x : ◀ A) → A
  

It can be combined with directions of parametricity.

  $ cat guardedparam.ny > guardedparam2.ny

  $ narya guardedparam2.ny
  A⁽ᵖ⁾
    : Timed⁽ᵖ⁾ A A
  

  $ cat guardedparam2.ny
  option {` first `} guarded {` second `}
  and {` third `} parametric p ≔ 2 ` last
  
  axiom A : Timed
  
  echo A⁽ᵖ⁾

  $ cp guardedparam2.ny guardedparam3.ny

  $ narya guardedparam3.ny
  A⁽ᵖ⁾
    : Timed⁽ᵖ⁾ A A
  

  $ diff guardedparam2.ny guardedparam3.ny

But not with anything else that sets the mode theory.

  $ narya -e 'option guarded and modal ≔ spatial'
   ￫ error[E2324]
   ￭ command-line exec string
   1 | option guarded and modal ≔ spatial
     ^ first clause
     ^ 'option' clause conflict
  
  [1]

  $ narya -e 'option dtt and guarded'
   ￫ error[E2324]
   ￭ command-line exec string
   1 | option dtt and guarded
     ^ first clause
     ^ 'option' clause conflict
  
  [1]

A mode theory is discrete relative to a *direction* of parametricity, so its discrete variant
is selected by a clause naming that direction rather than by a name of its own.

  $ narya -e 'option modal ≔ discrete tconn'
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option modal ≔ discrete tconn
     ^ invalid 'option modal':
       select modal discreteness by a 'discrete' clause, as in 'tconn (discrete ≔ p)'
  
  [1]

  $ narya -e 'option modal ≔ trivial (discrete ≔ p)'
   ￫ error[E2320]
   ￭ command-line exec string
   1 | option modal ≔ trivial (discrete ≔ p)
     ^ invalid 'option modal': the trivial mode theory has no discrete variant
  
  [1]

The direction named must be the one that the source declares, since that is the only one
there is.

  $ narya baddiscrete.ny
   ￫ error[E2325]
   ￭ $TESTCASE_ROOT/baddiscrete.ny
   2 | and modal ≔ tconn (discrete ≔ q)
     ^ 'discrete' clause names direction q, but there is no 'parametric' setting for it
  
  [1]

The transparency of a modality is part of the type theory too, so it is subject to the same
agreement.

  $ narya transparent.ny opaque.ny
   ￫ error[E2321]
   ￭ $TESTCASE_ROOT/opaque.ny
   1 | option modal ≔ functor
     ^ conflicting type theory options between file 'opaque.ny' and the options already in force:
       modality transparencies ((none) vs. ○=any)
  
  [1]

The letter and the arity of a direction of parametricity are both required by the syntax,
with no defaults: they are properties of the direction rather than of the theory as a whole.

  $ narya noarity.ny
   ￫ error[E0200]
   ￭ $TESTCASE_ROOT/noarity.ny
   3 | axiom A : Type
     ^ parse error: invalid syntax
  
  [1]

  $ narya noletter.ny
   ￫ error[E0200]
   ￭ $TESTCASE_ROOT/noletter.ny
   1 | option parametric ≔ 2
     ^ parse error: invalid syntax
  
  [1]

Strings executed with -e are not complete artifacts, so a string with no "option" command
accepts whatever type theory is in force, or the one given by the command-line flags.  A run
with no source file at all can also set the type theory by putting an "option" command at
the head of a string -- which is what the deprecated flags should be replaced by.

  $ narya -parametric -e 'axiom A : Type echo Id A'
   ￫ warning[E0101]
   ￮ deprecated: type theory command line flags (-parametric); use 'option' commands
  
   ￫ error[E2328]
   ￮ -parametric requires -direction, to name the direction of parametricity it adds
  
  [1]

  $ narya -e 'option parametric p (rel, Br) ≔ 2 axiom A : Type echo Br A'
  Br A
    : Type⁽ᵖ⁾ A A
  

Like that of a file, the "option" command of a string specifies a complete set of options, so
it must specify exactly the options in force.

  $ narya param.ny -e 'option parametric p (rel, Br) ≔ 2 echo Br A'
  Br A
    : Type⁽ᵖ⁾ A A
  
  Br A
    : Type⁽ᵖ⁾ A A
  

  $ narya param.ny -e 'option parametric p ≔ 2 echo Br A'
  Br A
    : Type⁽ᵖ⁾ A A
  
   ￫ error[E2321]
   ￭ command-line exec string
   1 | option parametric p ≔ 2 echo Br A
     ^ conflicting type theory options between command-line exec string and the options already in force:
       reflexivity names of direction p ((none) vs. rel,Br)
  
  [1]


Under higher observational type theory, a string sees the names it defines, whether or not
it is the source that fixes the type theory.

  $ narya -e 'echo glue'
  glue
    : (A : Type) (B : Type) (R : A → B → Type) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → Type⁽ᵉ⁾ A B
  

  $ narya -e 'axiom A : Type' -e 'echo glue'
  glue
    : (A : Type) (B : Type) (R : A → B → Type) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → Type⁽ᵉ⁾ A B
  

  $ narya hott.ny -e 'echo glue'
  refl a
    : Id A a a
  
  glue
    : (A : Type) (B : Type) (R : A → B → Type) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → Type⁽ᵉ⁾ A B
  

The names of the bootstrap belong to the type theory, so they can't be redefined.

  $ narya redef.ny
   ￫ error[E2102]
   ￭ $TESTCASE_ROOT/redef.ny
   1 | def glue : Type ≔ sig ()
     ^ can't redefine glue, which belongs to the type theory
  
  [1]

  $ narya -e 'axiom A : Type section S ≔ def glue : Type ≔ A end'
   ￫ error[E2102]
   ￭ command-line exec string
   1 | axiom A : Type section S ≔ def glue : Type ≔ A end
     ^ can't redefine glue, which belongs to the type theory
  
  [1]

Higher observational type theory is present also when directions of parametricity are added,
so the names of its bootstrap are reserved then too.

  $ narya -e 'option parametric p ≔ 2 def glue : Type ≔ sig () echo glue'
   ￫ error[E2102]
   ￭ command-line exec string
   1 | option parametric p ≔ 2 def glue : Type ≔ sig () echo glue
     ^ can't redefine glue, which belongs to the type theory
  
  glue
    : (A : Type) (B : Type) (R : A → B → Type) (trr : A → B)
      (liftr : (a : A) → R a (trr a))
      (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
      (uliftr
      : (a : A) (b : B) (r : R a b) → Id R (refl a) (utrr a b r) r (liftr a))
      (trl : B → A) (liftl : (b : B) → R (trl b) b)
      (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
      (uliftl
      : (a : A) (b : B) (r : R a b) → Id R (utrl a b r) (refl b) r (liftl b))
      → Type⁽ᵉ⁾ A B
  
  [1]



In interactive and ProofGeneral mode, the type theory is fixed by the first command that
depends on it.  We strip the ProofGeneral markup, to show only the messages.

  $ pgfilter () { tr -d '\033\f' | sed -e 's/\[[0-9;]*m//g' -e '/^\[data\]/,/\[narya\]$/d' -e '/^\[/d' -e '/^ *$/d' -e '/￫/d'; }

ProofGeneral sends a "chdir" before the first command, and may also send "display" and "show"
commands.  These don't depend on the type theory, so the options can come after them.

  $ printf '%s\n\f\n' 'chdir "."' 'display implicits ≔ off' 'show holes' 'option parametric p (rel, Br) ≔ 2' 'axiom A : Type' 'echo Br A' | narya -proofgeneral | pgfilter | grep -v -e directory -e TESTCASE -e '^  */'
   ￮ display set implicits to off
   ￮ no open holes
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
   ￮ axiom A assumed
  Br A
    : Type⁽ᵖ⁾ A A

Files imported interactively use the same type theory.

  $ printf '%s\n\f\n' 'option parametric p (rel, Br) ≔ 2' 'import "param"' 'echo Br A' | narya -source-only -proofgeneral | pgfilter
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
   ￮ loading file: $TESTCASE_ROOT/param.ny
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
   ￮ axiom A assumed
  Br A
    : Type⁽ᵖ⁾ A A
   ￮ file loaded: $TESTCASE_ROOT/param.ny (source)
  Br A
    : Type⁽ᵖ⁾ A A

In ProofGeneral, the "option" command fixes the type theory at once.  It can't be undone: the
only way to change the type theory is to restart Narya.

  $ printf '%s\n\f\n' 'option parametric p ≔ 2 and modal ≔ spatial' 'axiom A : Type' 'echo A⁽ᵖ⁾' 'undo 2' | narya -proofgeneral | pgfilter
   ￮ options set: parametric p ≔ 2, modal ≔ spatial
   ￮ axiom A assumed
  A⁽ᵖ⁾
    : Type⁽ᵖ⁾ A A
   ￮ not enough commands to undo

So there can't be another "option" command...

  $ printf '%s\n\f\n' 'option parametric p ≔ 2' 'option modal ≔ spatial' | narya -proofgeneral | pgfilter
   ￮ options set: parametric p ≔ 2, modal ≔ trivial
   1 | option modal ≔ spatial
     ^ 'option' must precede any other command and be unique
  0 6

...and it can't follow a command that depends on the type theory.

  $ printf '%s\n\f\n' 'axiom A : Type' 'option parametric p ≔ 2' | narya -proofgeneral | pgfilter
   ￮ axiom A assumed
   1 | option parametric p ≔ 2
     ^ 'option' must precede any other command and be unique
  0 6

But when ProofGeneral retracts a whole buffer, the commands that fixed the type theory are
undone, so an "option" command added at the top is at the start.  It is accepted if it agrees
with the type theory they fixed, and then there still can't be another one.

  $ printf '%s\n\f\n' 'axiom A : Type' 'undo 1' 'option modal ≔ trivial' 'option modal ≔ trivial' 'axiom A : Type' | narya -proofgeneral | pgfilter
   ￮ axiom A assumed
   ￮ 1 command undone
   ￮ options set: modal ≔ trivial
   1 | option modal ≔ trivial
     ^ 'option' must precede any other command and be unique
  0 6
   ￮ axiom A assumed

If it disagrees, it can only succeed after restarting Narya, which has its own error.  The
same goes for a command that failed.

  $ printf '%s\n\f\n' 'axiom A : Type' 'undo 1' 'option parametric p ≔ 2' | narya -proofgeneral | pgfilter
   ￮ axiom A assumed
   ￮ 1 command undone
   1 | option parametric p ≔ 2
     ^ the type theory was fixed by commands that have since been undone or that failed,
       and can only be changed by restarting Narya: directions (p vs. (none))
  0 6

  $ printf '%s\n\f\n' 'axiom A : Typo' 'option parametric p ≔ 2' | narya -proofgeneral | pgfilter
   1 | axiom A : Typo
     ^ unbound variable: Typo
  10 14
   1 | option parametric p ≔ 2
     ^ the type theory was fixed by commands that have since been undone or that failed,
       and can only be changed by restarting Narya: directions (p vs. (none))
  0 6

Only commands that are undone count: ProofGeneral doesn't tell Narya when it retracts a query,
so after one that succeeded the "option" command may still be misplaced.

  $ printf '%s\n\f\n' 'echo Type' 'option modal ≔ trivial' | narya -proofgeneral | pgfilter
  Type
    : Type
   1 | option modal ≔ trivial
     ^ 'option' must precede any other command and be unique
  0 6

  $ printf '%s\n\f\n' 'axiom A : Type' 'echo A' 'undo 1' 'option modal ≔ trivial' | narya -proofgeneral | pgfilter
   ￮ axiom A assumed
  A
    : Type
   ￮ 1 command undone
   ￮ options set: modal ≔ trivial

If it fails, it has no effect, and can be corrected.

  $ printf '%s\n\f\n' 'option parametric p ≔ 2 (external)' 'option parametric p ≔ 2' 'axiom A : Type' 'echo A⁽ᵖ⁾' | narya -proofgeneral | pgfilter
   1 | option parametric p ≔ 2 (external)
     ^ invalid type theory options:
       external parametricity requires a compatible mode theory, not trivial
  0 6
   ￮ options set: parametric p ≔ 2, modal ≔ trivial
   ￮ axiom A assumed
  A⁽ᵖ⁾
    : Type⁽ᵖ⁾ A A

  $ printf '%s\n\f\n' 'option parametric d ≔ 2 and modal ≔ spatial and modal ≔ functor' 'option parametric d ≔ 2' 'axiom A : Type' 'echo A⁽ᵈ⁾' | narya -proofgeneral | pgfilter
   1 | option parametric d ≔ 2 and modal ≔ spatial and modal ≔ functor
     ^ first clause
     ^ 'option' clause conflict
  52 69
   ￮ options set: parametric d ≔ 2, modal ≔ trivial
   ￮ axiom A assumed
  A⁽ᵈ⁾
    : Type⁽ᵈ⁾ A A

This includes errors that are only detected while installing the mode theory, such as a
transparency for a modality the theory doesn't have, or the wrong number of names.

  $ printf '%s\n\f\n' 'option modal ≔ spatial (transparent zzz ≔ any)' 'option modal ≔ spatial' 'axiom A : Type' | narya -proofgeneral | pgfilter
   1 | option modal ≔ spatial (transparent zzz ≔ any)
     ^ invalid type theory options:
       no generating modality named 'zzz', so it has no transparency
  0 6
   ￮ options set: modal ≔ spatial
   ￮ axiom A assumed

  $ printf '%s\n\f\n' 'option modal ≔ spatial (modalities ≔ a)' 'option modal ≔ spatial' 'axiom A : Type' | narya -proofgeneral | pgfilter
   1 | option modal ≔ spatial (modalities ≔ a)
     ^ invalid type theory options:
       wrong number of modality names for spatial mode theory (need 2)
  0 6
   ￮ options set: modal ≔ spatial
   ￮ axiom A assumed

A renaming in a failed command doesn't affect the default names.

  $ printf '%s\n\f\n' 'option modal ≔ spatial (modes ≔ U, modalities ≔ a)' 'option modal ≔ spatial' 'axiom A : Type' 'echo A' | narya -proofgeneral | pgfilter
   1 | option modal ≔ spatial (modes ≔ U, modalities ≔ a)
     ^ invalid type theory options:
       wrong number of modality names for spatial mode theory (need 2)
  0 6
   ￮ options set: modal ≔ spatial
   ￮ axiom A assumed
  A
    : Type

The names that a source gives to the modes, modalities, and modal cells of the mode theory
aren't part of the type theory, so sources that give them different names agree, and each
writes and displays them with its own names, including in binding notations defined with
other names.

  $ narya renamer.ny
  f
    : (X :♭| Type) → Type
  
  (x :♭| A) ⊗ A
    : Type
  

  $ narya renamer2.ny
  (x :β| A) ⊗ A
    : Type
  

A transparency is compared by the modality it belongs to, not by its name.

  $ narya badtransparent.ny
   ￫ error[E2321]
   ￭ $TESTCASE_ROOT/renamed.ny
   1 | option modal ≔ spatial (modes ≔ U, modalities ≔ b s, transparent b ≔ any)
     ^ conflicting type theory options between file 'renamed.ny' and the options already in force:
       modality transparencies (b=any vs. s=any)
  
  [1]

A string that doesn't specify the options uses the names given by the source that
specified them.

  $ narya renamed.ny -e 'echo f'
  f
    : (X :b| U) → U
  

  $ narya renamer.ny -e 'echo g'
  f
    : (X :♭| Type) → Type
  
  (x :♭| A) ⊗ A
    : Type
  
  g
    : (X :♭| Type) → Type
  
