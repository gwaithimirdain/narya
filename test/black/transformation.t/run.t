  $ narya -v transformation.ny
   ￫ info[I0100]
   ￮ options set: modal ≔ transformation
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ▱ defined
  
   ￫ info[I0000]
   ￮ constant induced defined
  


The 2-cell alpha only goes from ○ to ▱, not the other way, so there is no induced function ▱ A → ○ A.

  $ narya transformation.ny -e "def backwards (A :▱| DomType) (u : ▱ A) : ○ A := match u [ ▱. x ↦ ○. x ]"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def backwards (A :▱| DomType) (u : ▱ A) : ○ A := match u [ ▱. x ↦ ○. x ]
     ^ use of ▱ variable behind ○ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def backwards (A :▱| DomType) (u : ▱ A) : ○ A := match u [ ▱. x ↦ ○. x ]
     ^ use of ▱ variable behind ○ lock requires a key
  
  [1]

