The locking modality of a projection of a modal field is inferred if its head is a variable or
constant with projections, applications, and degeneracies applied to it.

  $ cat infer.ny >infer2.ny

  $ narya infer2.ny
  (((c :♭| _) .next :♭| _) .next :♭| _) .fld
    : N
  
  ((p .snd :♭| _) .next :♭| _) .fld
    : N
  
  ((p .snd :♭| _) .next :♭| _) .fld
    : N
  
  ((q :♭| _) .♯ .snd :♭| _) .fld
    : N
  
  ((q :♭| _) .♯ .snd :♭| _) .fld
    : N
  
  ((f n :♭| _) .next :♭| _) .fld
    : N
  
  (g N n 0 .fst :♭| _) .♯
    : N
  
  (g N n 0 .snd :♭| _) .fld
    : N
  
  (h .snd n 0 :♭| _) .fld
    : N
  
  (k 0 :♭| _) .♯
    : Vec 0
  
  ((e :♭| _) .next :♭| _) .fld
    : N⁽ᵉ⁾ (((c :♭| _) .next :♭| _) .fld) (((d :♭| _) .next :♭| _) .fld)
  
  ((refl c :♭| _) .next :♭| _) .fld
    : N⁽ᵉ⁾ (((c :♭| _) .next :♭| _) .fld) (((c :♭| _) .next :♭| _) .fld)
  
  ((ap f nm :♭| _) .next :♭| _) .fld
    : N⁽ᵉ⁾ (((f n :♭| _) .next :♭| _) .fld) (((f m :♭| _) .next :♭| _) .fld)
  
  (ap f nm :♭| _) .fld
    : N⁽ᵉ⁾ ((f n :♭| _) .fld) ((f m :♭| _) .fld)
  
  (ap f (refl n) :♭| _) .fld
    : N⁽ᵉ⁾ ((f n :♭| _) .fld) ((f n :♭| _) .fld)
  
  ((f⁽ᵉᵉ⁾ (refl nm) :♭| _) .next :♭| _) .fld
    : N⁽ᵉᵉ⁾ (((ap f (refl n) :♭| _) .next :♭| _) .fld)
        (((ap f (refl m) :♭| _) .next :♭| _) .fld)
        (((ap f nm :♭| _) .next :♭| _) .fld)
        (((ap f nm :♭| _) .next :♭| _) .fld)
  
  (f⁽ᵉᵉ⁾ nm⁽ᵉ¹⁾ :♭| _) .fld
    : N⁽ᵉᵉ⁾ ((ap f nm :♭| _) .fld) ((ap f nm :♭| _) .fld)
        ((ap f (refl n) :♭| _) .fld) ((ap f (refl m) :♭| _) .fld)
  
  (ap g N⁽ᵉ⁾ nm (refl n) .snd :♭| _) .fld
    : N⁽ᵉ⁾ ((g N n n .snd :♭| _) .fld) ((g N m n .snd :♭| _) .fld)
  
  (ap g N⁽ᵉ⁾ nm (refl n) .fst :♭| _) .♯
    : N⁽ᵉ⁾ ((g N n n .fst :♭| _) .♯) ((g N m n .fst :♭| _) .♯)
  
  (C⁽ᵉ⁾ .trr c :♭| _) .fld
    : N
  

This works for a type that isn't in scope, belonging to a file imported only by a compiled file.

  $ narya uses.ny

  $ ls *.nyo
  infer2.nyo
  modal.nyo
  uses.nyo

  $ cat >indirect.ny <<END
  > option modal ≔ spatial
  > import "uses"
  > echo f n .next .fld
  > END

  $ cat indirect.ny >indirect2.ny

  $ narya indirect2.ny
  ((f n :♭| _) .next :♭| _) .fld
    : _OUT_OF_SCOPE.N
  

  $ narya -source-only indirect2.ny
  ((f n :♭| _) .next :♭| _) .fld
    : _OUT_OF_SCOPE.N
  

It works for anonymous types, and for a name whose only modal version is in a type defined by a
command that was undone.

  $ narya -v -fake-interact 'option modal ≔ spatial axiom A : Type axiom f : A → codata [ (x :♭| _) .fld : A ] axiom a : A echo f a .fld'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ hint[H0403]
   ￭ command line fake-interact
   1 | option modal ≔ spatial axiom A : Type axiom f : A → codata [ (x :♭| _) .fld : A ] axiom a : A echo f a .fld
     ^ codata encountered outside case tree, wrapping in implicit let-binding
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
  (f a :♭| _) .fld
    : A
  

  $ narya -v -fake-interact 'option modal ≔ spatial axiom A : Type def C : Type ≔ codata [ (x :♭| _) .fld : A ] undo 1 def D : Type ≔ codata [ x .fld : A ] axiom f : A → D axiom a : A echo f a .fld'
   ￫ info[I0100]
   ￮ options set: modal ≔ spatial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant C defined
  
   ￫ info[I0006]
   ￮ 1 command undone
  
   ￫ info[I0000]
   ￮ constant D defined
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
  f a .fld
    : A
  

It doesn't work if the type depends on the arguments in such a way that we can't tell what record
type it is without them.

  $ narya -e 'option modal ≔ spatial import "modal" def idfn (A : Type) (a : A) : A ≔ a axiom c : C echo idfn C c .fld'
   ￫ error[E1712]
   ￭ command-line exec string
   1 | option modal ≔ spatial import "modal" def idfn (A : Type) (a : A) : A ≔ a axiom c : C echo idfn C c .fld
     ^ field fld is modal with left adjoint ♭, so projecting it from this term, whose type can't be guessed in advance, requires a locking annotation such as (_ : ♭ | _) .fld
  
  [1]

  $ narya -e 'option modal ≔ spatial import "modal" def T (n : N) : Type ≔ match n [ zero. ↦ C | suc. _ ↦ N ] axiom t : (n : N) → T n echo t 0 .fld echo (t 0 :♭| _) .fld'
   ￫ error[E1712]
   ￭ command-line exec string
   1 | option modal ≔ spatial import "modal" def T (n : N) : Type ≔ match n [ zero. ↦ C | suc. _ ↦ N ] axiom t : (n : N) → T n echo t 0 .fld echo (t 0 :♭| _) .fld
     ^ field fld is modal with left adjoint ♭, so projecting it from this term, whose type can't be guessed in advance, requires a locking annotation such as (_ : ♭ | _) .fld
  
  (t 0 :♭| _) .fld
    : N
  
  [1]

Nor for heads of other forms.

  $ narya -e 'option modal ≔ spatial import "modal" axiom f : N → C axiom n : N echo ((x ↦ f x) : N → C) n .fld'
   ￫ error[E1712]
   ￭ command-line exec string
   1 | option modal ≔ spatial import "modal" axiom f : N → C axiom n : N echo ((x ↦ f x) : N → C) n .fld
     ^ field fld is modal with left adjoint ♭, so projecting it from this term, whose type can't be guessed in advance, requires a locking annotation such as (_ : ♭ | _) .fld
  
  [1]

The inferred lock must still be justified.

  $ narya -e 'option modal ≔ spatial import "modal" axiom f : N → C def bad (n : N) : N ≔ f n .fld'
   ￫ error[E1705]
   ￭ command-line exec string
   1 | option modal ≔ spatial import "modal" axiom f : N → C def bad (n : N) : N ≔ f n .fld
     ^ use of id variable behind ♭ lock requires a key
  
  [1]

  $ narya -e 'option modal ≔ spatial import "modal" axiom f : N → C echo f 0 0 .fld echo f .fld echo f 0 .foo .fld'
   ￫ error[E0701]
   ￭ command-line exec string
   1 | option modal ≔ spatial import "modal" axiom f : N → C echo f 0 0 .fld echo f .fld echo f 0 .foo .fld
     ^ attempt to apply/instantiate
         f 0
       of type
         C
       which is not a function-type or universe
  
   ￫ error[E0800]
   ￭ command-line exec string
   1 | option modal ≔ spatial import "modal" axiom f : N → C echo f 0 0 .fld echo f .fld echo f 0 .foo .fld
     ^ term f has no field named fld
  
   ￫ error[E0800]
   ￭ command-line exec string
   1 | option modal ≔ spatial import "modal" axiom f : N → C echo f 0 0 .fld echo f .fld echo f 0 .foo .fld
     ^ codata type C has no field named foo
  
  [1]

With a discrete modality, some fields don't exist at higher dimensions.

  $ cat discrete.ny >discrete2.ny

  $ narya discrete2.ny
  (f n0 .a :♭| _) .fst
    : N
  
  ((f n0 :♭| _) .b :♭| _) .fst
    : N
  
  rel f n2 .a .snd
    : N⁽ᵖ⁾ (f n0 .a .snd) (f n1 .a .snd)
  
  ((ap f (refl n0) :♭| _) .b :♭| _) .fst
    : N⁽ᵉ⁾ (((f n0 :♭| _) .b :♭| _) .fst) (((f n0 :♭| _) .b :♭| _) .fst)
  

  $ narya discrete.ny -e 'echo rel f n2 .a .fst'
  (f n0 .a :♭| _) .fst
    : N
  
  ((f n0 :♭| _) .b :♭| _) .fst
    : N
  
  rel f n2 .a .snd
    : N⁽ᵖ⁾ (f n0 .a .snd) (f n1 .a .snd)
  
  ((ap f (refl n0) :♭| _) .b :♭| _) .fst
    : N⁽ᵉ⁾ (((f n0 :♭| _) .b :♭| _) .fst) (((f n0 :♭| _) .b :♭| _) .fst)
  
   ￫ error[E1713]
   ￭ command-line exec string
   1 | echo rel f n2 .a .fst
     ^ field fst does not exist at this dimension: its modality ♭ is discrete there
  
  [1]

  $ narya discrete.ny -e 'echo rel f n2 .b .fst'
  (f n0 .a :♭| _) .fst
    : N
  
  ((f n0 :♭| _) .b :♭| _) .fst
    : N
  
  rel f n2 .a .snd
    : N⁽ᵖ⁾ (f n0 .a .snd) (f n1 .a .snd)
  
  ((ap f (refl n0) :♭| _) .b :♭| _) .fst
    : N⁽ᵉ⁾ (((f n0 :♭| _) .b :♭| _) .fst) (((f n0 :♭| _) .b :♭| _) .fst)
  
   ￫ error[E1713]
   ￭ command-line exec string
   1 | echo rel f n2 .b .fst
     ^ field b does not exist at this dimension: its modality ♭ is discrete there
  
  [1]

  $ narya discrete.ny -e 'echo rel f n2 .b .snd'
  (f n0 .a :♭| _) .fst
    : N
  
  ((f n0 :♭| _) .b :♭| _) .fst
    : N
  
  rel f n2 .a .snd
    : N⁽ᵖ⁾ (f n0 .a .snd) (f n1 .a .snd)
  
  ((ap f (refl n0) :♭| _) .b :♭| _) .fst
    : N⁽ᵉ⁾ (((f n0 :♭| _) .b :♭| _) .fst) (((f n0 :♭| _) .b :♭| _) .fst)
  
   ￫ error[E1713]
   ￭ command-line exec string
   1 | echo rel f n2 .b .snd
     ^ field b does not exist at this dimension: its modality ♭ is discrete there
  
  [1]
