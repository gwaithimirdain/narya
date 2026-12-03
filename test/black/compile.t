Import compiled files

  $ cat >one.ny <<EOF
  > axiom A : Type
  > EOF

  $ cat >two.ny <<EOF
  > import "one"
  > axiom a0 : A
  > EOF

  $ narya one.ny

  $ narya -v two.ny
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/one.ny (compiled)
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  

Merely touching a file doesn't make it be recompiled, since what matters is its contents

  $ touch one.ny

  $ narya -v two.ny
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/one.ny (compiled)
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  

Modified files are recompiled, even if their modification time is older than that of the
compiled file

  $ echo '` a comment' >> one.ny

  $ touch -t 202001010000 one.ny

  $ narya -v two.ny
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/one.ny
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/one.ny (source)
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  

A file declares its own type theory, so a command-line flag that disagrees with it is an
error rather than a reason to recompile.  (Under the old flag-based scheme the same library
could be compiled under several different type theories, one after another; now a file is
compiled under exactly the one it declares.)

  $ narya -dtt -v two.ny
   ￫ warning[E0110]
   ￮ deprecated: setting the type theory on the command line (-dtt); use 'option' commands in the source file instead, or -e "option ..." when there is no file
  
   ￫ error[E2321]
   ￮ conflicting type theory options between file 'two.ny' and
     the command line:
     theory (parametricity vs. higher observational type theory), arity (1 vs. 2), direction letter (d vs. e), reflexivity names ((none) vs. refl,Id,ap), parametricity (external vs. internal), mode theory (discrete tconn vs. trivial)
  
  [1]

  $ narya two.ny

Requiring a file multiple times

  $ cat >three.ny <<EOF
  > import "one"
  > axiom a1 : A
  > EOF

  $ narya three.ny

  $ cat >four.ny <<EOF
  > import "one"
  > import "two"
  > import "three"
  > axiom a2 : Id A a0 a1
  > EOF

  $ narya -v four.ny
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/one.ny (compiled)
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/two.ny (compiled)
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/three.ny (compiled)
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  

Files are recompiled if their dependencies need to be

  $ echo '` another comment' >> one.ny

  $ narya -v four.ny
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/one.ny
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/one.ny (source)
  
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/two.ny
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/two.ny (source)
  
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/three.ny
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/three.ny (source)
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  

A file is recompiled if a file it imports has changed since it was compiled, even if that import
has been recompiled since then by another file

  $ echo '` yet another comment' >> one.ny

  $ narya three.ny

  $ narya -v four.ny
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/one.ny (compiled)
  
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/two.ny
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/two.ny (source)
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/three.ny (compiled)
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  

A file that was reformatted when it was compiled isn't recompiled because of that

  $ cat >unformatted.ny <<EOF
  > axiom   B :Type
  > EOF

  $ narya unformatted.ny

  $ cat unformatted.ny
  axiom B : Type

  $ narya -v -e 'import "unformatted"'
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/unformatted.ny (compiled)
  

A file is loaded from source if a file it imports has no compiled version at all: whether an
import is compiled and up to date is asked about that import, not about the file importing it.

  $ cat >five.ny <<EOF
  > import "two"
  > EOF

  $ narya five.ny

  $ rm one.nyo

  $ narya -v five.ny
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/two.ny
  
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/one.ny
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/one.ny (source)
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/two.ny (source)
  

Circular dependency

  $ cat >foo.ny <<EOF
  > import "bar"
  > EOF

  $ cat >bar.ny <<EOF
  > import "foo"
  > EOF

  $ narya foo.ny
   ￫ error[E2300]
   ￮ circular imports:
     $TESTCASE_ROOT/foo.ny
       imports $TESTCASE_ROOT/bar.ny
       imports $TESTCASE_ROOT/foo.ny
  
  [1]

Import is relative to the file's directory

  $ mkdir subdir

  $ cat >subdir/one.ny <<EOF
  > axiom A:Type
  > EOF

  $ cat >subdir/two.ny <<EOF
  > import "one"
  > axiom a : A
  > EOF

  $ narya subdir/one.ny

  $ narya subdir/two.ny

  $ narya -v -e 'import "subdir/two"'
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/subdir/one.ny (compiled)
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/subdir/two.ny (compiled)
  

A file isn't loaded twice even if referred to in different ways

  $ narya -v -e 'import "subdir/one"' -e 'import "subdir/two"'
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/subdir/one.ny (compiled)
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/subdir/two.ny (compiled)
  

Notations are used from explicitly imported files, but not transitively.

  $ cat >n1.ny <<EOF
  > axiom A:Type
  > axiom f : A -> A -> A
  > axiom a:A
  > EOF

  $ cat >n2.ny <<EOF
  > import "n1"
  > notation(0) x "&" y := f x y
  > EOF

  $ cat >n3.ny <<EOF
  > import "n1"
  > import "n2"
  > notation(0) x "%" y := f x y
  > EOF

  $ narya n1.ny

  $ narya n2.ny

  $ narya n1.ny n3.ny -e 'echo a % a'
   ￫ warning[E2209]
   ￮ replacing printing notation for f (previous notation will still be parseable)
  
  a % a
    : A
  

  $ narya n1.ny n3.ny -e 'echo a & a'
   ￫ warning[E2209]
   ￮ replacing printing notation for f (previous notation will still be parseable)
  
  a
    : A
  
   ￫ error[E0200]
   ￭ command-line exec string
   1 | echo a & a
     ^ parse error: invalid syntax
  
  [1]

Quitting in imports quits only that file

  $ cat >qone.ny <<EOF
  > axiom A : Type
  > quit
  > axiom B : Type
  > EOF

  $ narya qone.ny

  $ cat >qtwo.ny <<EOF
  > import "qone"
  > axiom a0 : A
  > EOF

  $ narya -v qtwo.ny
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/qone.ny (compiled)
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
Dimensions work in files loaded from source

  $ cat >dim.ny <<EOF
  > axiom A:Type
  > axiom a0:A
  > axiom a1:A
  > axiom a2 : Id A a0 a1
  > EOF

  $ narya dim.ny

  $ narya -v -e 'import "dim" echo a2'
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/dim.ny (compiled)
  
  a2
    : Id A a0 a1
  
Echos are not re-executed in compiled files

  $ cat >echo.ny <<EOF
  > axiom A:Type
  > echo A
  > EOF

  $ narya -e 'import "echo"'
  A
    : Type
  

  $ narya -e 'import "echo"'
   ￫ warning[W2400]
   ￮ not re-executing echo/synth/show commands when loading compiled file $TESTCASE_ROOT/echo.nyo
  

With -no-write-compiled, no compiled files are written, but existing ones are still loaded

  $ cat >nw1.ny <<EOF
  > axiom A : Type
  > EOF

  $ cat >nw2.ny <<EOF
  > import "nw1"
  > axiom a0 : A
  > EOF

  $ narya -no-write-compiled nw2.ny

  $ test -e nw1.nyo || test -e nw2.nyo || echo none
  none

  $ narya nw1.ny

  $ narya -no-write-compiled -v nw2.ny
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/nw1.ny (compiled)
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  

  $ test -e nw1.nyo && (test -e nw2.nyo || echo only nw1)
  only nw1

A file loaded through a symlink has its compiled version next to the symlink, and is recompiled
when the symlink's target is modified

  $ mkdir symlib symproj

  $ cat >symlib/one.ny <<EOF
  > axiom A : Type
  > EOF

  $ ln -s ../symlib/one.ny symproj/one.ny

  $ cat >symproj/two.ny <<EOF
  > import "one"
  > axiom a : A
  > EOF

  $ narya symproj/two.ny

  $ test -e symproj/one.nyo && (test -e symlib/one.nyo || echo next to symlink)
  next to symlink

  $ touch -t 202001010000 symlib/one.ny symproj/one.nyo symproj/two.ny symproj/two.nyo

  $ touch -h -t 202001010000 symproj/one.ny

  $ cat >symlib/one.ny <<EOF
  > axiom A : Type
  > axiom B : Type
  > EOF

  $ narya -v symproj/two.ny
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/symproj/one.ny
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/symproj/one.ny (source)
  
   ￫ info[I0001]
   ￮ axiom a assumed
  

The same file referred to with ".." is not loaded twice

  $ mkdir -p dots/sub

  $ cat >dots/d1.ny <<EOF
  > axiom A : Type
  > EOF

  $ narya -v -e 'import "dots/d1"' -e 'import "dots/sub/../d1"'
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/dots/d1.ny
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/dots/d1.ny (source)
  

Nor if one of them is given on the command line

  $ narya -v dots/sub/../d1.ny -e 'import "dots/d1"'
   ￫ info[I0001]
   ￮ axiom A assumed
  

Incomplete compiled files are ignored and the source loaded instead, which writes a
complete compiled file again

  $ cat >full.ny <<EOF
  > axiom B : Type
  > axiom b : B
  > EOF

  $ cat >usefull.ny <<EOF
  > import "full"
  > axiom b' : B
  > EOF

  $ narya full.ny

  $ cp full.nyo full.nyo.orig

  $ : >full.nyo

  $ narya -v usefull.ny
   ￫ info[I0003]
   ￮ loading file: $TESTCASE_ROOT/full.ny
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom b assumed
  
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/full.ny (source)
  
   ￫ info[I0001]
   ￮ axiom b' assumed
  

  $ tail -n 1 full.nyo
  end of narya compiled file

  $ head -c 20 full.nyo.orig >full.nyo

  $ narya usefull.ny

  $ tail -n 1 full.nyo
  end of narya compiled file

  $ head -c 700 full.nyo.orig >full.nyo

  $ narya usefull.ny

  $ tail -n 1 full.nyo
  end of narya compiled file

  $ size=$(wc -c <full.nyo.orig)

  $ head -c $((size - 1)) full.nyo.orig >full.nyo

  $ narya usefull.ny

  $ tail -n 1 full.nyo
  end of narya compiled file

  $ narya -v usefull.ny
   ￫ info[I0004]
   ￮ file loaded: $TESTCASE_ROOT/full.ny (compiled)
  
   ￫ info[I0001]
   ￮ axiom b' assumed
  

No temporary files are left behind

  $ ls | grep tmp
  [1]

Metavariables from compiled files work

  $ cat >hasmeta.ny <<EOF
  > def ℕ : Type ≔ data [ zero. | suc. (n : ℕ) ]
  > def f (n : ℕ) : ℕ ≔ suc. (match n [ zero. ↦ zero. | suc. k ↦ k ])
  > EOF

  $ cat >usesmeta.ny <<EOF
  > import "hasmeta"
  > def t : Id ℕ (f zero.) (suc. zero.) ≔ refl (suc. zero.)
  > EOF

  $ narya hasmeta.ny

  $ narya usesmeta.ny

The imports of a file loaded from its compiled version, which are copied into the compiled versions of files that import it, refer to their files by the identifiers of the current run, not those of the run that compiled it.

  $ echo 'axiom Y : Type → Type' >idy.ny
  $ echo 'import "idy"' >idq.ny
  $ echo 'axiom X : Type' >idx.ny
  $ echo 'import "idq"' >idp.ny
  $ cat >idg.ny <<EOF
  > import "idx"
  > import "idp"
  > import "idq"
  > def gx : Type ≔ X
  > EOF
  $ cat >idb.ny <<EOF
  > import "idg"
  > echo gx
  > EOF

  $ narya idq.ny

  $ narya idg.ny

  $ narya idb.ny
  _OUT_OF_SCOPE.X
    : Type
  

A file reachable along several import paths is saved only once among the imports of a compiled file, so these lists don't grow exponentially with the depth of diamonds in the import graph.

  $ echo 'axiom D0 : Type' > d0.ny
  $ for i in $(seq 1 14); do
  >   echo "import \"d$((i-1))\"" > l$i.ny
  >   echo "import \"d$((i-1))\"" > r$i.ny
  >   printf 'import "l%d"\nimport "r%d"\n' $i $i > d$i.ny
  > done
  $ echo 'import "d14"' > diamond.ny

  $ narya diamond.ny

  $ [ $(wc -c < d14.nyo) -lt 50000 ] && echo small
  small

  $ narya -v diamond.ny 2>&1 | grep -c compiled
  43
