  $ narya -v strongly_guarded.ny
   ￫ info[I0100]
   ￮ options set: modal ≔ strongly guarded
  
   ￫ info[I0000]
   ￮ constant ▶ defined
  
   ￫ info[I0000]
   ￮ constant ▶' defined
  
   ￫ info[I0000]
   ￮ constant later_neg defined
  
   ￫ info[I0000]
   ￮ constant next defined
  
   ￫ info[I0000]
   ￮ constant ◀ defined
  
   ￫ info[I0000]
   ￮ constant previous defined
  
   ￫ info[I0000]
   ￮ constant unit defined
  
   ￫ info[I0000]
   ￮ constant counit defined
  
   ￫ info[I0000]
   ￮ constant counit_inv defined
  
   ￫ info[I0000]
   ￮ constant ■ defined
  
   ￫ info[I0000]
   ￮ constant ▲ defined
  
   ￫ info[I0000]
   ￮ constant ▲pos defined
  
   ￫ info[I0000]
   ￮ constant ◆ defined
  
   ￫ info[I0000]
   ￮ constant ■▶_to defined
  
   ￫ info[I0000]
   ￮ constant ■▶_from defined
  
   ￫ info[I0000]
   ￮ constant ■◀_to defined
  
   ￫ info[I0000]
   ￮ constant ■◀_from defined
  
   ￫ info[I0000]
   ￮ constant lim_to_1 defined
  
   ￫ info[I0000]
   ￮ constant 1_to_0 defined
  
   ￫ info[I0000]
   ￮ constant 0_to_1 defined
  
   ￫ info[I0000]
   ￮ constant ■pos defined
  
   ￫ info[I0000]
   ￮ constant const▶ defined
  
   ￫ info[I0000]
   ￮ constant const◀ defined
  
   ￫ info[I0000]
   ￮ constant const▲◆ defined
  
   ￫ info[I0000]
   ￮ constant const▲■ defined
  
   ￫ info[I0000]
   ￮ constant special_to defined
  
   ￫ info[I0000]
   ￮ constant special_from defined
  
   ￫ info[I0000]
   ￮ constant ▶▲■ defined
  
   ￫ info[I0000]
   ￮ constant ▶▲■_in defined
  
   ￫ info[I0000]
   ￮ constant ▶▲■_out defined
  
   ￫ info[I0000]
   ￮ constant ▶▲■_beta defined
  
   ￫ info[I0000]
   ￮ constant ▶▶▲ defined
  
   ￫ info[I0000]
   ￮ constant ▶▶▲_in defined
  
   ￫ info[I0000]
   ￮ constant ▶▶▲_out defined
  
   ￫ info[I0000]
   ￮ constant ℕ defined
  
   ￫ info[I0000]
   ￮ constant Bool defined
  
   ￫ info[I0000]
   ￮ constant not◀ defined
  
   ￫ info[I0000]
   ￮ constant W defined
  
   ￫ info[I0000]
   ￮ constant root defined
  

There are no cells ▶ ⇒ 1, or 1 ⇒ ◀, or ◆ ⇒ ◆◀, or ◆◀ ⇒ ■, or ◆▶ ⇒ ◆.

  $ narya strongly_guarded.ny -e "def f (A : Timed) (x :▶| A) : A := x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def f (A : Timed) (x :▶| A) : A := x
     ^ use of ▶ variable behind id lock requires a key
  
  [1]

  $ narya strongly_guarded.ny -e "def f (A :◀| Timed) (x : A) : ◀ A := ◀. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def f (A :◀| Timed) (x : A) : ◀ A := ◀. x
     ^ use of id variable behind ◀ lock requires a key
  
  [1]

  $ narya strongly_guarded.ny -e "def f (A :◆◀| Timed) (x :◆| A) : ◆ (◀ A) := ◆. (◀. x)"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def f (A :◆◀| Timed) (x :◆| A) : ◆ (◀ A) := ◆. (◀. x)
     ^ use of ◆ variable behind ◆◀ lock requires a key
  
  [1]

  $ narya strongly_guarded.ny -e "def f (A :■| Timed) (x :◆◀| A) : ■pos A := ■. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def f (A :■| Timed) (x :◆◀| A) : ■pos A := ■. x
     ^ use of ◆◀ variable behind ■ lock requires a key
  
  [1]

  $ narya strongly_guarded.ny -e "def f (A :◆| Timed) (x :◆▶| A) : ◆ A := ◆. x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def f (A :◆| Timed) (x :◆▶| A) : ◆ A := ◆. x
     ^ use of ◆▶ variable behind ◆ lock requires a key
  
  [1]

The modality ▶ can be a window only for nonrecursive datatypes with one constructor, and ◀ only for nonrecursive ones.

  $ narya strongly_guarded.ny -e "def f (n :▶| ℕ) : ℕ := match n [ zero. |-> zero. | suc. n |-> zero. ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def f (n :▶| ℕ) : ℕ := match n [ zero. |-> zero. | suc. n |-> zero. ]
     ^ window modality ▶ has transparency 'singleton', but a datatype with recursive constructors requires at least 'finitary'
  
  [1]

  $ narya strongly_guarded.ny -e "def f (n :◀| ℕ) : ℕ := match n [ zero. |-> zero. | suc. n |-> suc. (f n) ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def f (n :◀| ℕ) : ℕ := match n [ zero. |-> zero. | suc. n |-> suc. (f n) ]
     ^ window modality ◀ has transparency 'nonrecursive', but a datatype with recursive constructors requires at least 'finitary'
  
  [1]

The modality ▶ has no right adjoint.

  $ narya strongly_guarded.ny -e "def f (A :▶| Timed) : Timed := codata [ (_ :▶| _) .g : A ]"
   ￫ error[E1711]
   ￭ command-line exec string
   1 | def f (A :▶| Timed) : Timed := codata [ (_ :▶| _) .g : A ]
     ^ modal field annotation ▶ is not sinister
  
  [1]
