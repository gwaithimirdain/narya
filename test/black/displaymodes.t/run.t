This tests the "display modes" option, which controls whether the output of
echo, synth, and about ends with a line showing the mode of the term, and
likewise for the type of a hole.

  $ D="axiom D : Disc"
  $ A="axiom A : Type"
  $ F="def f (X : Type) : Type ≔ X"
  $ TCONN="option modal ≔ tconn"

By default, modes are not displayed:

  $ narya -e "$TCONN" -e "$D" -e "$A" -e "echo D" -e "echo A"
  D
    : Disc
  
  A
    : Type
  

The interactive command displays them, in all three commands:

  $ narya -e "$TCONN" -e "$D" -e "$A" -e "$F" -e "display modes := on" -e "echo D" -e "echo A" -e "synth D" -e "synth f A" -e "about f" -e "about D"
  D
    : Disc
    @ Disc
  
  A
    : Type
    @ Type
  
  D
    : Disc
    @ Disc
  
  f A
    : Type
    @ Type
  
  X ↦ X
    : (X : Type) → Type
    @ Type
  
  D
    : Disc
    @ Disc
  

The flag -show-modes has the same effect, and -hide-modes is the default:

  $ narya -e "$TCONN" -show-modes -e "$D" -e "echo D" -e "display modes := off" -e "echo D"
  D
    : Disc
    @ Disc
  
  D
    : Disc
  
  $ narya -e "$TCONN" -hide-modes -e "$D" -e "echo D"
  D
    : Disc
  

It can also be turned off and toggled:

  $ narya -v -e "$TCONN" -e "$D" -e "display modes ≔ toggle" -e "echo D" -e "display modes ≔ toggle" -e "echo D" -e "display modes ≔ on" -e "echo D" -e "display modes ≔ off" -e "echo D"
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ tconn
  
   ￫ info[I0001]
   ￮ axiom D assumed
  
   ￫ info[I0101]
   ￮ display set modes to on
  
  D
    : Disc
    @ Disc
  
   ￫ info[I0101]
   ￮ display set modes to off
  
  D
    : Disc
  
   ￫ info[I0101]
   ￮ display set modes to on
  
  D
    : Disc
    @ Disc
  
   ￫ info[I0101]
   ￮ display set modes to off
  
  D
    : Disc
  

In a hole, the mode shown is that of the hole, which can differ from that of the
definition containing it:

  $ cat >hole.ny <<EOF
  > axiom k (X :△| Disc) (x :△| X) : Type
  > axiom D : Disc
  > def g (d :△| D) : Type ≔ k D ?
  > display modes ≔ on
  > echo in 0 d
  > echo in 0 D
  > echo g
  > def g2 (d :△| D) : Type ≔ ?
  > show holes
  > EOF
  $ narya -v -e "$TCONN" -fake-interact=hole.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ tconn
  
   ￫ info[I0001]
   ￮ axiom k assumed
  
   ￫ info[I0001]
   ￮ axiom D assumed
  
   ￫ info[I0000]
   ￮ constant g defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     d :△| D (locked: △)
     ----------------------------------------------------------------------
     D
  
   ￫ info[I0101]
   ￮ display set modes to on
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     d :△| D (locked: △)
     ----------------------------------------------------------------------
     D
       @ Disc
  
  d
    : D
    @ Disc
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     d :△| D (locked: △)
     ----------------------------------------------------------------------
     D
       @ Disc
  
  D
    : Disc
    @ Disc
  
  g
    : (d :△| D) → Type
    @ Type
  
   ￫ info[I0000]
   ￮ constant g2 defined, containing 1 hole
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     d :△| D
     ----------------------------------------------------------------------
     Type
       @ Type
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     d :△| D (locked: △)
     ----------------------------------------------------------------------
     D
       @ Disc
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     d :△| D
     ----------------------------------------------------------------------
     Type
       @ Type
  

It respects renaming of modes, and works in the trivial mode theory:

  $ narya -e "option modal ≔ tconn (modes ≔ Set Space)" -e "axiom D : Set" -e "display modes ≔ on" -e "echo D"
  D
    : Set
    @ Set
  
  $ narya -e "$A" -e "display modes ≔ on" -e "echo A"
  A
    : Type
    @ Type
  

The mode comes on its own line also when the term and type are long:

  $ narya -e "$A" -e "axiom aVeryLongName : A → A → A → A → A → A" -e "axiom anotherVeryLongName : A" -e "axiom B : A → A → Type" -e "axiom b (x y : A) : B (aVeryLongName x x x x x) (aVeryLongName y y y y y)" -e "display modes ≔ on" -e "echo b (aVeryLongName anotherVeryLongName anotherVeryLongName anotherVeryLongName anotherVeryLongName anotherVeryLongName) anotherVeryLongName"
  b
    (aVeryLongName anotherVeryLongName anotherVeryLongName
       anotherVeryLongName anotherVeryLongName anotherVeryLongName)
    anotherVeryLongName
    : B
        (aVeryLongName
           (aVeryLongName anotherVeryLongName anotherVeryLongName
              anotherVeryLongName anotherVeryLongName anotherVeryLongName)
           (aVeryLongName anotherVeryLongName anotherVeryLongName
              anotherVeryLongName anotherVeryLongName anotherVeryLongName)
           (aVeryLongName anotherVeryLongName anotherVeryLongName
              anotherVeryLongName anotherVeryLongName anotherVeryLongName)
           (aVeryLongName anotherVeryLongName anotherVeryLongName
              anotherVeryLongName anotherVeryLongName anotherVeryLongName)
           (aVeryLongName anotherVeryLongName anotherVeryLongName
              anotherVeryLongName anotherVeryLongName anotherVeryLongName))
        (aVeryLongName anotherVeryLongName anotherVeryLongName
           anotherVeryLongName anotherVeryLongName anotherVeryLongName)
    @ Type
  
