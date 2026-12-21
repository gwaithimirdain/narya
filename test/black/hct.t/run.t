  $ narya -v sqrt.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant √A defined
  
   ￫ info[I0001]
   ￮ axiom s0 assumed
  
   ￫ info[I0001]
   ￮ axiom s1 assumed
  
   ￫ info[I0001]
   ￮ axiom s2 assumed
  
  s2 .root
    : A
  
  s2 .root
    : A
  
   ￫ info[I0001]
   ￮ axiom s00 assumed
  
   ￫ info[I0001]
   ￮ axiom s01 assumed
  
   ￫ info[I0001]
   ￮ axiom s10 assumed
  
   ￫ info[I0001]
   ￮ axiom s11 assumed
  
   ￫ info[I0001]
   ￮ axiom s02 assumed
  
   ￫ info[I0001]
   ￮ axiom s12 assumed
  
   ￫ info[I0001]
   ￮ axiom s20 assumed
  
   ￫ info[I0001]
   ￮ axiom s21 assumed
  
   ￫ info[I0001]
   ￮ axiom s22 assumed
  
  s22 .root.1
    : Br A (s20 .root) (s21 .root)
  
  sym s22 .root.1
    : Br A (s02 .root) (s12 .root)
  
  rel s2 .root.1
    : Br A (s2 .root) (s2 .root)
  
  s2⁽ᵖ¹⁾ .root.1
    : Br A (rel s0 .root) (rel s1 .root)
  
  rel s2 .root.1
    : Br A (s2 .root) (s2 .root)
  
  s0⁽ᵖᵖ⁾ .root.1
    : Br A (rel s0 .root) (rel s0 .root)
  
  s0⁽ᵖᵖ⁾ .root.1
    : Br A (rel s0 .root) (rel s0 .root)
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ info[I0000]
   ￮ constant √f defined
  
   ￫ info[I0001]
   ￮ axiom b0 assumed
  
   ￫ info[I0001]
   ￮ axiom b1 assumed
  
   ￫ info[I0001]
   ￮ axiom b2 assumed
  
  f b0 b1 b2
    : A
  
   ￫ info[I0001]
   ￮ axiom t00 assumed
  
   ￫ info[I0001]
   ￮ axiom t01 assumed
  
   ￫ info[I0001]
   ￮ axiom t10 assumed
  
   ￫ info[I0001]
   ￮ axiom t11 assumed
  
   ￫ info[I0001]
   ￮ axiom t02 assumed
  
   ￫ info[I0001]
   ￮ axiom t12 assumed
  
   ￫ info[I0001]
   ￮ axiom t20 assumed
  
   ￫ info[I0001]
   ￮ axiom t21 assumed
  
   ￫ info[I0001]
   ￮ axiom t22 assumed
  
  rel f t20 t21 (sym t22)
    : Br A (f t00 t01 t02) (f t10 t11 t12)
  
  rel f t02 t12 t22
    : Br A (f t00 t10 t20) (f t01 t11 t21)
  
   ￫ info[I0001]
   ￮ axiom a assumed
  
   ￫ info[I0000]
   ￮ constant √a defined
  
  a
    : A
  
  rel a
    : Br A a a
  
  rel a
    : Br A a a
  
   ￫ info[I0000]
   ￮ constant s2' defined
  
  a
    : A
  
  rel f b2 b2 b2⁽ᵖ¹⁾
    : Br A (f b0 b0 (rel b0)) (f b1 b1 (rel b1))
  
  rel a
    : Br A a a
  
   ￫ info[I0000]
   ￮ constant ID defined
  
   ￫ info[I0000]
   ￮ constant √IDA defined
  
   ￫ info[I0000]
   ￮ constant η defined
  
   ￫ info[I0001]
   ￮ axiom a0 assumed
  
   ￫ info[I0001]
   ￮ axiom a1 assumed
  
   ￫ info[I0001]
   ￮ axiom a2 assumed
  
  a0
    : A
  
  a1
    : A
  
  a2
    : Br A a0 a1
  
   ￫ info[I0001]
   ￮ axiom u0 assumed
  
   ￫ info[I0001]
   ￮ axiom u1 assumed
  
   ￫ info[I0001]
   ￮ axiom u2 assumed
  
  u2 .root
    : ID A
  
   ￫ info[I0000]
   ￮ constant u2' defined, containing 2 holes
  
   ￫ info[I3003]
   ￮ hole ?0:
     
     ----------------------------------------------------------------------
     ID⁽ᵖ⁾ (Br A) (rel u0 .root) (rel u1 .root)
  
   ￫ info[I3003]
   ￮ hole ?1:
     
     ----------------------------------------------------------------------
     ID A
  
   ￫ info[I0001]
   ￮ axiom u00 assumed
  
   ￫ info[I0001]
   ￮ axiom u01 assumed
  
   ￫ info[I0001]
   ￮ axiom u02 assumed
  
   ￫ info[I0001]
   ￮ axiom u10 assumed
  
   ￫ info[I0001]
   ￮ axiom u11 assumed
  
   ￫ info[I0001]
   ￮ axiom u12 assumed
  
   ￫ info[I0001]
   ￮ axiom u20 assumed
  
   ￫ info[I0001]
   ￮ axiom u21 assumed
  
   ￫ info[I0001]
   ￮ axiom u22 assumed
  
  u22 .root.1
    : ID⁽ᵖ⁾ (Br A) (u20 .root) (u21 .root)
  
  sym u22 .root.1
    : ID⁽ᵖ⁾ (Br A) (u02 .root) (u12 .root)
  
   ￫ info[I0000]
   ￮ constant u22' defined, containing 3 holes
  
   ￫ info[I3003]
   ￮ hole ?2:
     
     ----------------------------------------------------------------------
     ID⁽ᵖᵖ⁾ A⁽ᵖᵖ⁾ (u02⁽ᵖ¹⁾ .root.1) (u12⁽ᵖ¹⁾ .root.1) (u20⁽ᵖ¹⁾ .root.1)
       (u21⁽ᵖ¹⁾ .root.1)
  
   ￫ info[I3003]
   ￮ hole ?3:
     
     ----------------------------------------------------------------------
     ID⁽ᵖ⁾ (Br A) (u20 .root) (u21 .root)
  
   ￫ info[I3003]
   ￮ hole ?4:
     
     ----------------------------------------------------------------------
     ID⁽ᵖ⁾ (Br A) (u02 .root) (u12 .root)
  
   ￫ error[E3002]
   ￮ file sqrt.ny contains open holes
  
  [1]

  $ narya -v 2dsqrt.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant √√A defined
  
   ￫ info[I0001]
   ￮ axiom s000 assumed
  
   ￫ info[I0001]
   ￮ axiom s001 assumed
  
   ￫ info[I0001]
   ￮ axiom s002 assumed
  
   ￫ info[I0001]
   ￮ axiom s010 assumed
  
   ￫ info[I0001]
   ￮ axiom s011 assumed
  
   ￫ info[I0001]
   ￮ axiom s012 assumed
  
   ￫ info[I0001]
   ￮ axiom s020 assumed
  
   ￫ info[I0001]
   ￮ axiom s021 assumed
  
   ￫ info[I0001]
   ￮ axiom s022 assumed
  
   ￫ info[I0001]
   ￮ axiom s100 assumed
  
   ￫ info[I0001]
   ￮ axiom s101 assumed
  
   ￫ info[I0001]
   ￮ axiom s102 assumed
  
   ￫ info[I0001]
   ￮ axiom s110 assumed
  
   ￫ info[I0001]
   ￮ axiom s111 assumed
  
   ￫ info[I0001]
   ￮ axiom s112 assumed
  
   ￫ info[I0001]
   ￮ axiom s120 assumed
  
   ￫ info[I0001]
   ￮ axiom s121 assumed
  
   ￫ info[I0001]
   ￮ axiom s122 assumed
  
   ￫ info[I0001]
   ￮ axiom s200 assumed
  
   ￫ info[I0001]
   ￮ axiom s201 assumed
  
   ￫ info[I0001]
   ￮ axiom s202 assumed
  
   ￫ info[I0001]
   ￮ axiom s210 assumed
  
   ￫ info[I0001]
   ￮ axiom s211 assumed
  
   ￫ info[I0001]
   ￮ axiom s212 assumed
  
   ￫ info[I0001]
   ￮ axiom s220 assumed
  
   ￫ info[I0001]
   ￮ axiom s221 assumed
  
   ￫ info[I0001]
   ￮ axiom s222 assumed
  
  s222 .rroot.12
    : Br A (s220 .rroot.12) (s221 .rroot.12)
  
  s222⁽¹³²⁾ .rroot.12
    : Br A (s202 .rroot.12) (s212 .rroot.12)
  
  s222⁽²³¹⁾ .rroot.12
    : Br A (s022 .rroot.12) (s122 .rroot.12)
  
  s222⁽²¹³⁾ .rroot.12
    : Br A (sym s220 .rroot.12) (sym s221 .rroot.12)
  
  s222⁽³²¹⁾ .rroot.12
    : Br A (sym s022 .rroot.12) (sym s122 .rroot.12)
  
  s222⁽³¹²⁾ .rroot.12
    : Br A (sym s202 .rroot.12) (sym s212 .rroot.12)
  
   ￫ info[I0000]
   ￮ constant ID2 defined
  
   ￫ info[I0000]
   ￮ constant √√ID2A defined
  
   ￫ info[I0000]
   ￮ constant t defined
  
   ￫ info[I0001]
   ￮ axiom a00 assumed
  
   ￫ info[I0001]
   ￮ axiom a01 assumed
  
   ￫ info[I0001]
   ￮ axiom a02 assumed
  
   ￫ info[I0001]
   ￮ axiom a10 assumed
  
   ￫ info[I0001]
   ￮ axiom a11 assumed
  
   ￫ info[I0001]
   ￮ axiom a12 assumed
  
   ￫ info[I0001]
   ￮ axiom a20 assumed
  
   ￫ info[I0001]
   ￮ axiom a21 assumed
  
   ￫ info[I0001]
   ￮ axiom a22 assumed
  
   ￫ info[I0000]
   ￮ constant ta defined
  
  t⁽ᵖᵖ⁾ a22 .rroot.12
    : ID2 A
  
  t⁽ᵖᵖ⁾ (sym a22) .rroot.12
    : ID2 A
  
  a00
    : A
  
  a00
    : A
  
  a01
    : A
  
  a10
    : A
  
  a02
    : Br A a00 a01
  
  a20
    : Br A a00 a10
  
  a10
    : A
  
  a01
    : A
  
  a11
    : A
  
  a11
    : A
  
  a12
    : Br A a10 a11
  
  a21
    : Br A a01 a11
  
  a20
    : Br A a00 a10
  
  a02
    : Br A a00 a01
  
  a21
    : Br A a01 a11
  
  a12
    : Br A a10 a11
  
  a22
    : A⁽ᵖᵖ⁾ a02 a12 a20 a21
  
  sym a22
    : A⁽ᵖᵖ⁾ a20 a21 a02 a12
  
  t⁽ᵖᵖ⁾ (sym a22) .rroot.12
    : ID2 A
  
  t⁽ᵖᵖ⁾ (sym a22) .rroot.12
    : ID2 A
  
  a10
    : A
  
  a10
    : A
  
  a20
    : Br A a00 a10
  
  a20
    : Br A a00 a10
  

  $ narya -v sqrtsqrt.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant √A defined
  
   ￫ info[I0000]
   ￮ constant √√A defined
  
   ￫ info[I0000]
   ￮ constant √_√A defined
  
   ￫ info[I0000]
   ￮ constant f defined
  
   ￫ info[I0000]
   ￮ constant g defined
  
   ￫ info[I0000]
   ￮ constant fg defined
  
   ￫ info[I0000]
   ￮ constant gf defined
  
  $ cat >sqrterr.ny <<EOF
  > option parametric p (rel, Br) ≔ 2
  > axiom A : Type
  > def √A : Type ≔ codata [ x .root.p : A ]
  > axiom B : Type
  > axiom f (y0 y1 : B) (y2 : Br B y0 y1) : A
  > def √f2 (b : B) : √A ≔ [ .root.p ↦ f b.0 b.1 b.2 | .root.pp ↦ f ]
  > EOF

  $ narya -v sqrterr.ny
   ￫ info[I0100]
   ￮ options set: parametric p (rel, Br) ≔ 2, modal ≔ trivial
  
   ￫ info[I0001]
   ￮ axiom A assumed
  
   ￫ info[I0000]
   ￮ constant √A defined
  
   ￫ info[I0001]
   ￮ axiom B assumed
  
   ￫ info[I0001]
   ￮ axiom f assumed
  
   ￫ error[E1403]
   ￭ $TESTCASE_ROOT/sqrterr.ny
   6 | def √f2 (b : B) : √A ≔ [ .root.p ↦ f b.0 b.1 b.2 | .root.pp ↦ f ]
     ^ method 'root.pp' in comatch doesn't occur in codata type
  
  [1]

  $ cat >flderr.ny <<EOF
  > def A:Type:=sig(x:Type)
  > axiom a:A
  > axiom b:A
  > axiom c:Id A a b
  > echo c .x.1
  > EOF

  $ narya flderr.ny
   ￫ error[E0801]
   ￭ $TESTCASE_ROOT/flderr.ny
   5 | echo c .x.1
     ^ field x of record type
         A⁽ᵉ⁾ a b
       has intrinsic dimension 0 and used at dimension e, can't have suffix .1
  
  [1]

Higher fields are only allowed in directions of parametricity, not in the direction of higher observational type theory, since a higher codatatype doesn't have a consistent fibrancy there.  Otherwise its fibrancy could relate an element to one with a different value of the field (issue #258).

  $ cat >hott.ny <<EOF
  > def Bit : Type ≔ data [ lo. | hi. ]
  > def Flag : Type ≔ codata [ x .tag.e : Bit ]
  > EOF

  $ narya hott.ny
   ￫ error[E1509]
   ￭ $TESTCASE_ROOT/hott.ny
   2 | def Flag : Type ≔ codata [ x .tag.e : Bit ]
     ^ higher field tag.e involves direction e of higher observational type theory:
       higher fields are only allowed in directions of parametricity
  
  [1]

The same goes for a higher field whose dimension only partly involves that direction.

  $ narya -e 'option parametric p ≔ 2' -e 'def Bit : Type ≔ data [ lo. | hi. ]' -e 'def Flag : Type ≔ codata [ x .tag.pe : Bit | x .tag2.ep : Bit | x .ok.p : Bit ]'
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def Flag : Type ≔ codata [ x .tag.pe : Bit | x .tag2.ep : Bit | x .ok.p : Bit ]
     ^ higher field tag.pe involves direction e of higher observational type theory:
       higher fields are only allowed in directions of parametricity
  
   ￫ error[E1509]
   ￭ command-line exec string
   1 | def Flag : Type ≔ codata [ x .tag.pe : Bit | x .tag2.ep : Bit | x .ok.p : Bit ]
     ^ higher field tag2.ep involves direction e of higher observational type theory:
       higher fields are only allowed in directions of parametricity
  
  [1]
