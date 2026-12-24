option dtt

{` Basic higher groupoid operations `}

def concat (A : Type) (x y z : A) (p : Id A x y) (q : Id A y z) : Id A x z
  ≔ refl ((y ↦ Id A x y) : A → Type) q .trr.1 p

def inverse (A : Type) (x y : A) (p : Id A x y) : Id A y x
  ≔ refl ((z ↦ Id A z x) : A → Type) p .trr.1 (refl x)

def concat_p1 (A : Type) (x y : A) (p : Id A x y)
  : Id (Id A x y) (concat A x y y p (refl y)) p
  ≔ refl ((q ↦ Id (Id A x y) q p) : Id A x y → Type)
        (refl ((z ↦ Id A x z) : A → Type) (refl y) .liftr.1 p)
      .trr.1 (refl p)

{` Paulin-Mohring J `}

def J (A : Type) (a : A) (P : (y : A) → Id A a y → Type)
  (pa : P a (refl a)) (b : A) (p : Id A a b)
  : P b p
  ≔
  let sq ≔ refl ((y ↦ Id A a y) : A → Type) p in
  let q ≔ sq .trr.1 (refl a) in
  let s ≔ sq .liftr.1 (refl a) in
  refl P q (sym s) .trr.1 pa

{` Homotopy theory `}

def isEquiv (A B : Type) (f : A → B) : Type ≔ sig (
  sect : B → A,
  issect : (b : B) → Id B (f (sect b)) b,
  retr : B → A,
  isretr : (a : A) → Id A (retr (f a)) a )

def isContr (A : Type) : Type ≔ sig (
  center : A,
  contract : (a : A) → Id A a center )

{` Parametricity `}

def Gel (A : Type) (B : A → Type) : Type⁽ᵈ⁾ A ≔ sig ( x .ungel : B x.0 )

{` An ∞-semicategory is a graph with a composition operation, together with, for each object x, a displayed ∞-semicategory structure on the displayed graph of commutative triangles with vertex x lying over their opposite edge. `}

def Semicat (Ob : Type) (Hom : Ob → Ob → Type) : Type ≔ codata [
| C .comp : (x y z : Ob) → Hom y z → Hom x y → Hom x z
| C .coh
  : (x : Ob)
    → Semicat⁽ᵈ⁾ {Ob} (Gel Ob (Hom x)) {Hom}
        ({y} f {z} h ↦
         Gel (Hom y z)
           (g ↦ Id (Hom x z) (C .comp x y z g (f .ungel)) (h .ungel))) C ]

{` Unraveling this once, we obtain "generalized associativity", which is an inner 3-horn composite where one of the input faces is reflexivity. `}

def gassoc (Ob : Type) (Hom : Ob → Ob → Type) (C : Semicat Ob Hom)
  (x y z u : Ob) (f : Hom x y) (g : Hom y z) (h : Hom z u) (gf : Hom x z)
  (hgf : Hom x u) (comp_gf : Id (Hom x z) (C .comp x y z g f) gf)
  (comp_h_gf : Id (Hom x u) (C .comp x z u h gf) hgf)
  : Id (Hom x u) (C .comp x y u (C .comp y z u h g) f) hgf
  ≔ C
      .coh x
      .comp {y} (f,) {z} (gf,) {u} (hgf,) {h} (comp_h_gf,) {g} (comp_gf,)
      .ungel

{` Generalized associativity specializes to ordinary associativity when the other two input faces are also reflexivity. `}

def assoc (Ob : Type) (Hom : Ob → Ob → Type) (C : Semicat Ob Hom)
  (x y z u : Ob) (f : Hom x y) (g : Hom y z) (h : Hom z u)
  : Id (Hom x u) (C .comp x y u (C .comp y z u h g) f)
      (C .comp x z u h (C .comp x y z g f))
  ≔ gassoc Ob Hom C x y z u f g h (C .comp x y z g f)
      (C .comp x z u h (C .comp x y z g f)) (refl _) (refl _)

{` If only one of the two inputs to generalized associativity is reflexivity, then the output is a concatenation of the other input with ordinary associativity.  We prove this with J. `}

def gassoc_1p_is_concat (Ob : Type) (Hom : Ob → Ob → Type)
  (C : Semicat Ob Hom) (x y z u : Ob) (f : Hom x y) (g : Hom y z)
  (h : Hom z u) (hgf : Hom x u)
  (comp_h_gf : Id (Hom x u) (C .comp x z u h (C .comp x y z g f)) hgf)
  : Id (Id (Hom x u) (C .comp x y u (C .comp y z u h g) f) hgf)
      (concat (Hom x u) (C .comp x y u (C .comp y z u h g) f)
         (C .comp x z u h (C .comp x y z g f)) hgf
         (assoc Ob Hom C x y z u f g h) comp_h_gf)
      (gassoc Ob Hom C x y z u f g h (C .comp x y z g f) hgf
         (refl (C .comp x y z g f)) comp_h_gf)
  ≔ J (Hom x u) (C .comp x z u h (C .comp x y z g f))
      (hgf comp_h_gf ↦
       Id (Id (Hom x u) (C .comp x y u (C .comp y z u h g) f) hgf)
         (concat (Hom x u) (C .comp x y u (C .comp y z u h g) f)
            (C .comp x z u h (C .comp x y z g f)) hgf
            (assoc Ob Hom C x y z u f g h) comp_h_gf)
         (gassoc Ob Hom C x y z u f g h (C .comp x y z g f) hgf
            (refl (C .comp x y z g f)) comp_h_gf))
      (concat_p1 (Hom x u) (C .comp x y u (C .comp y z u h g) f)
         (C .comp x z u h (C .comp x y z g f))
         (assoc Ob Hom C x y z u f g h)) hgf comp_h_gf

def gassoc_p1_is_concat (Ob : Type) (Hom : Ob → Ob → Type)
  (C : Semicat Ob Hom) (x y z u : Ob) (f : Hom x y) (g : Hom y z)
  (h : Hom z u) (gf : Hom x z)
  (comp_gf : Id (Hom x z) (C .comp x y z g f) gf)
  : Id
      (Id (Hom x u) (C .comp x y u (C .comp y z u h g) f)
         (C .comp x z u h gf))
      (concat (Hom x u) (C .comp x y u (C .comp y z u h g) f)
         (C .comp x z u h (C .comp x y z g f)) (C .comp x z u h gf)
         (assoc Ob Hom C x y z u f g h) (ap (C .comp x z u h) comp_gf))
      (gassoc Ob Hom C x y z u f g h gf (C .comp x z u h gf) comp_gf
         (refl (C .comp x z u h gf)))
  ≔ J (Hom x z) (C .comp x y z g f)
      (gf comp_gf ↦
       Id
         (Id (Hom x u) (C .comp x y u (C .comp y z u h g) f)
            (C .comp x z u h gf))
         (concat (Hom x u) (C .comp x y u (C .comp y z u h g) f)
            (C .comp x z u h (C .comp x y z g f)) (C .comp x z u h gf)
            (assoc Ob Hom C x y z u f g h) (ap (C .comp x z u h) comp_gf))
         (gassoc Ob Hom C x y z u f g h gf (C .comp x z u h gf) comp_gf
            (refl (C .comp x z u h gf))))
      (concat_p1 (Hom x u) (C .comp x y u (C .comp y z u h g) f)
         (C .comp x z u h (C .comp x y z g f))
         (assoc Ob Hom C x y z u f g h)) gf comp_gf

{` Unraveling twice, we obtain a "generalized pentagon". `}

def gpentagon (Ob : Type) (Hom : Ob → Ob → Type) (C : Semicat Ob Hom)
  (x y z u v : Ob) (f : Hom x y) (g : Hom y z) (h : Hom z u) (k : Hom u v)
  (gf : Hom x z) (hg : Hom y u) (kh : Hom z v) (hgf : Hom x u)
  (khg : Hom y v) (khgf : Hom x v)
  (comp_gf : Id (Hom x z) (C .comp x y z g f) gf)
  (comp_hg : Id (Hom y u) (C .comp y z u h g) hg)
  (comp_kh : Id (Hom z v) (C .comp z u v k h) kh)
  (comp_hg_f : Id (Hom x u) (C .comp x y u hg f) hgf)
  (comp_h_gf : Id (Hom x u) (C .comp x z u h gf) hgf)
  (comp_khg_f : Id (Hom x v) (C .comp x y v khg f) khgf)
  (comp_k_hgf : Id (Hom x v) (C .comp x u v k hgf) khgf)
  (comp_k_hg : Id (Hom y v) (C .comp y u v k hg) khg)
  (comp_h_g_f : Id (Id (Hom x u)) (ap (C .comp x y u) comp_hg (refl f))
                  (refl hgf)
                  (gassoc Ob Hom C x y z u f g h gf hgf comp_gf comp_h_gf)
                  comp_hg_f)
  (comp_k_hg_f : Id (Id (Hom x v)) (ap (C .comp x y v) comp_k_hg (refl f))
                   (refl khgf)
                   (gassoc Ob Hom C x y u v f hg k hgf khgf comp_hg_f
                      comp_k_hgf) comp_khg_f)
  : Id (Id (Hom x v))
      (ap (C .comp x y v)
         (gassoc Ob Hom C y z u v g h k hg khg comp_hg comp_k_hg) (refl f))
      (refl khgf)
      (gassoc Ob Hom C x y z v f g (C .comp z u v k h) gf khgf comp_gf
         (gassoc Ob Hom C x z u v gf h k hgf khgf comp_h_gf comp_k_hgf))
      comp_khg_f
  ≔ sym
      (C
       .coh x
       .coh {y} (f,)
       .comp {z} {(gf,)} {(g,)} ((comp_gf,),) {u} {(hgf,)} {(hg,)}
         ((comp_hg_f,),) {v} {(khgf,)} {(khg,)} ((comp_khg_f,),) {k}
         {(comp_k_hgf,)} {(comp_k_hg,)} (sym (comp_k_hg_f,),) {h}
         {(comp_h_gf,)} {(comp_hg,)} (sym (comp_h_g_f,),)
       .ungel) .ungel

{` When as many inputs as possible are reflexivities, this specializes to a "pre-pentagon": a square with associativity on the bottom, reflexivity on the top, and generalized associativities applied to associativities on the left and right. `}

def pre_pentagon (Ob : Type) (Hom : Ob → Ob → Type) (C : Semicat Ob Hom)
  (x y z u v : Ob) (f : Hom x y) (g : Hom y z) (h : Hom z u) (k : Hom u v)
  : Id (Id (Hom x v))
      (ap (C .comp x y v) (assoc Ob Hom C y z u v g h k) (refl f))
      (refl (C .comp x u v k (C .comp x z u h (C .comp x y z g f))))
      (gassoc Ob Hom C x y z v f g (C .comp z u v k h) (C .comp x y z g f)
         (C .comp x u v k (C .comp x z u h (C .comp x y z g f))) (refl _)
         (assoc Ob Hom C x z u v (C .comp x y z g f) h k))
      (gassoc Ob Hom C x y u v f (C .comp y z u h g) k
         (C .comp x z u h (C .comp x y z g f))
         (C .comp x u v k (C .comp x z u h (C .comp x y z g f)))
         (assoc Ob Hom C x y z u f g h) (refl _))
  ≔ gpentagon Ob Hom C x y z u v f g h k (C .comp x y z g f)
      (C .comp y z u h g) (C .comp z u v k h)
      (C .comp x z u h (C .comp x y z g f))
      (C .comp y u v k (C .comp y z u h g))
      (C .comp x u v k (C .comp x z u h (C .comp x y z g f))) (refl _)
      (refl _) (refl _) (assoc Ob Hom C x y z u f g h) (refl _)
      (gassoc Ob Hom C x y u v f (C .comp y z u h g) k
         (C .comp x z u h (C .comp x y z g f))
         (C .comp x u v k (C .comp x z u h (C .comp x y z g f)))
         (assoc Ob Hom C x y z u f g h) (refl _)) (refl _) (refl _)
      (refl _) (refl _)

{` Transporting across our computations of generalized associativity, we obtain the Stasheff pentagon, incarnated as a square with associativity on the bottom, reflexivity on the top, and binary composites of two associativities on the left and right. `}

def pentagon (Ob : Type) (Hom : Ob → Ob → Type) (C : Semicat Ob Hom)
  (x y z u v : Ob) (f : Hom x y) (g : Hom y z) (h : Hom z u) (k : Hom u v)
  : Id (Id (Hom x v))
      (ap (C .comp x y v) (assoc Ob Hom C y z u v g h k) (refl f))
      (refl (C .comp x u v k (C .comp x z u h (C .comp x y z g f))))
      (concat (Hom x v)
         (C .comp x y v (C .comp y z v (C .comp z u v k h) g) f)
         (C .comp x z v (C .comp z u v k h) (C .comp x y z g f))
         (C .comp x u v k (C .comp x z u h (C .comp x y z g f)))
         (assoc Ob Hom C x y z v f g (C .comp z u v k h))
         (assoc Ob Hom C x z u v (C .comp x y z g f) h k))
      (concat (Hom x v)
         (C .comp x y v (C .comp y u v k (C .comp y z u h g)) f)
         (C .comp x u v k (C .comp x y u (C .comp y z u h g) f))
         (C .comp x u v k (C .comp x z u h (C .comp x y z g f)))
         (assoc Ob Hom C x y u v f (C .comp y z u h g) k)
         (ap (C .comp x u v k) (assoc Ob Hom C x y z u f g h)))
  ≔ (Hom x v)⁽ᵉᵉᵉ⁾
        (refl (ap (C .comp x y v) (assoc Ob Hom C y z u v g h k) (refl f)))
        (refl
           (refl (C .comp x u v k (C .comp x z u h (C .comp x y z g f)))))
        (gassoc_1p_is_concat Ob Hom C x y z v f g (C .comp z u v k h)
           (C .comp x u v k (C .comp x z u h (C .comp x y z g f)))
           (assoc Ob Hom C x z u v (C .comp x y z g f) h k))
        (gassoc_p1_is_concat Ob Hom C x y u v f (C .comp y z u h g) k
           (C .comp x z u h (C .comp x y z g f))
           (assoc Ob Hom C x y z u f g h))
      .trl (pre_pentagon Ob Hom C x y z u v f g h k)

{` An isomorphism in an ∞-semicategory is a morphism such that pre- and post-composing with it are equivalences of hom-types. `}

def isIso (Ob : Type) (Hom : Ob → Ob → Type) (C : Semicat Ob Hom)
  (x y : Ob) (f : Hom x y)
  : Type
  ≔ sig (
  isequiv_postcomp : (z : Ob)
                     → isEquiv (Hom z x) (Hom z y) (g ↦ C .comp z x y f g),
  isequiv_precomp : (z : Ob)
                    → isEquiv (Hom y z) (Hom x z) (g ↦ C .comp x y z g f) )

{`  An ∞-category is an ∞-semicategory that is "complete" in the sense that every object is the source of a unique isomorphism. `}

def isoFrom (Ob : Type) (Hom : Ob → Ob → Type) (C : Semicat Ob Hom)
  (x : Ob)
  : Type
  ≔ sig (
  tgt : Ob,
  iso : Hom x tgt,
  isiso : isIso Ob Hom C x tgt iso )

def Cat : Type ≔ sig (
  ob : Type,
  hom : ob → ob → Type,
  semi : Semicat ob hom,
  complete : (x : ob) → isContr (isoFrom ob hom semi x) )

{` In particular, we get identity morphisms this way. `}

def id (C : Cat) (x : C .ob) : C .hom x x
  ≔ C
      .complete x
      .center
      .isiso
      .isequiv_postcomp x
      .retr (C .complete x .center .iso)
