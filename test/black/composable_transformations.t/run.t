  $ narya -v composable_transformations.ny
   ￫ info[I0100]
   ￮ options set: higher observational type theory, modal ≔ composable transformations
  
   ￫ info[I0000]
   ￮ constant ○ defined
  
   ￫ info[I0000]
   ￮ constant ▱ defined
  
   ￫ info[I0000]
   ￮ constant ▹ defined
  
   ￫ info[I0000]
   ￮ constant alpha_map defined
  
   ￫ info[I0000]
   ￮ constant beta_map defined
  
   ￫ info[I0000]
   ￮ constant gamma_map defined
  
   ￫ info[I0000]
   ￮ constant composed defined
  
   ￫ info[I0000]
   ￮ constant composed_ok defined
  


There is no 2-cell in the reverse direction, so there is no induced function ▹ A → ○ A.

  $ narya composable_transformations.ny -e "def backwards (A :▹| DomMode) (u : ▹ A) : ○ A := match u [ ▹. x ↦ ○. x ]"
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def backwards (A :▹| DomMode) (u : ▹ A) : ○ A := match u [ ▹. x ↦ ○. x ]
     ^ use of ▹ variable behind ○ lock requires a key
  
   ￫ error[E1705]
   ￭ command-line exec string
   1 | def backwards (A :▹| DomMode) (u : ▹ A) : ○ A := match u [ ▹. x ↦ ○. x ]
     ^ use of ▹ variable behind ○ lock requires a key
  
  [1]


