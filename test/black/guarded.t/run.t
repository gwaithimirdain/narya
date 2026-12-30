  $ narya -v guarded.ny
   ￫ info[I0100]
   ￮ options set: modal ≔ guarded
  
   ￫ info[I0000]
   ￮ constant ▸ defined
  
   ￫ info[I0000]
   ￮ constant next defined
  
   ￫ info[I0000]
   ￮ constant next2 defined
  
   ￫ info[I0000]
   ￮ constant □ defined
  
   ￫ info[I0000]
   ￮ constant box defined
  
   ￫ info[I0000]
   ￮ constant unbox defined
  
   ￫ info[I0000]
   ￮ constant box_from_later defined
  
   ￫ info[I0000]
   ￮ constant box_later_from_box defined
  


There is no cell in the reverse direction of next, so a ▸-locked value cannot be used directly.

  $ narya guarded.ny -e "def backwards (A : Timed) (x :▸| A) : A := x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def backwards (A : Timed) (x :▸| A) : A := x
     ^ use of ▸ variable behind id lock requires a key
  
  [1]


Nor is there a cell going from more laters to fewer.

  $ narya guarded.ny -e "def backwards2 (A :▸| Timed) (x :▸▸| A) : ▸ A := x"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def backwards2 (A :▸| Timed) (x :▸▸| A) : ▸ A := x
     ^ use of ▸▸ variable behind id lock requires a key
  
  [1]

The modality ▸ doesn't preserve the empty type, so it can't be a window for matching on it.

  $ narya guarded.ny -e "def ∅ : Timed := data []" -e "def f (x :▸| ∅) : ∅ := match x [ ]"
   ￫ error[E1715]
   ￭ command-line exec string
   1 | def f (x :▸| ∅) : ∅ := match x [ ]
     ^ window modality ▸ has transparency 'singleton', but a datatype with zero or multiple constructors requires at least 'nonrecursive'
  
  [1]
