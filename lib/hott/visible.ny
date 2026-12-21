{` A glue type is an identification of types built from a correspondence R that is 1-1, i.e. for each a the type of pairs (b, r) with r : R a b is contractible, and likewise for each b.  We take the components of the 1-1 correspondence as separate arguments: the centers of contraction (trr, liftr) and (trl, liftl), and their uniqueness. `}
def glue (A : Type) (B : Type) (R : A → B → Type) (trr : A → B)
  (liftr : (a : A) → R a (trr a))
  (utrr : (a : A) (b : B) (r : R a b) → Id B b (trr a))
  (uliftr : (a : A) (b : B) (r : R a b) → Id (R a) (utrr a b r) r (liftr a))
  (trl : B → A) (liftl : (b : B) → R (trl b) b)
  (utrl : (a : A) (b : B) (r : R a b) → Id A a (trl b))
  (uliftl : (a : A) (b : B) (r : R a b)
            → Id R (utrl a b r) (refl b) r (liftl b))
  : Id Type A B
  ≔ sig (
  x .unglue : R x.0 x.1 )
