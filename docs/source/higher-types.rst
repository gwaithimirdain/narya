Higher datatypes and codatatypes
================================

There are many possible kinds of datatypes and codatatypes that make use of higher-dimensional structure.

Higher inductive types
----------------------

By a "higher inductive type" we mean a datatype with constructors whose *output* is a higher-dimensional version of itself.  At present, these higher dimensions can only be in directions of :ref:`Parametricity`, not in the direction ``e`` of :ref:`Higher Observational Type Theory` or in mixed dimensions involving it.  (This restriction may be lifted in the future.)  Thus, in this section we assume ``option parametric p (rel, Br) ≔ 2``.

A simple example is an "interval" with two points and a bridge connecting them:

.. code-block:: none

   option parametric p (rel, Br) ≔ 2

   def I : Type ≔ data [
   | zero.
   | one.
   | seg.p. : Br I zero. one.
   ]

The name of the third constructor is just ``seg``, and the suffix ``p`` is a marker indicating that it is a 1-dimensional constructor in the direction ``p``.  A higher constructor must always be given an explicit output type, which must be a fully instantiated version of the datatype being defined, of the dimension indicated by the suffix.  The boundary appearing in this type can use the previously declared constructors.

Applying higher constructors
^^^^^^^^^^^^^^^^^^^^^^^^^^^^

A higher constructor can only be used to construct elements of a higher-dimensional version of the datatype.  When it is applied, the suffix is replaced by digits indicating which dimensions of that type correspond to those of the constructor.  Thus, just as a 0-dimensional constructor also constructs elements of all higher-dimensional versions of its datatype (see :ref:`Id of datatypes`), a 1-dimensional constructor like ``seg`` has one version ``seg.1.`` at the 1-dimensional type ``Br I``, two versions ``seg.1.`` and ``seg.2.`` at the 2-dimensional type ``I⁽ᵖᵖ⁾``, and so on:

.. code-block:: none

   def s1 : I⁽ᵖᵖ⁾ {zero.} {zero.} (rel (zero. : I)) {one.} {one.} (rel (one. : I)) seg. seg.
     ≔ seg.1.
   def s2 : I⁽ᵖᵖ⁾ {zero.} {one.} seg. {zero.} {one.} seg. (rel (zero. : I)) (rel (one. : I))
     ≔ seg.2.

As this example shows, if the constructor and the type are both 1-dimensional, so that ``1`` is the only possible suffix, then it can be omitted.  In all other cases the suffix is required.  The two squares above are symmetric to each other: ``sym s1`` is equal to ``seg.2.`` and ``sym s2`` to ``seg.1.``, while ``rel (seg. : Br I zero. one.)`` is equal to ``seg.2.``.

A 2-dimensional constructor is declared with a suffix like ``pp``, and used with a suffix of two distinct digits.  For instance, here is a torus:

.. code-block:: none

   def T : Type ≔ data [
   | pt.
   | a.p. : Br T pt. pt.
   | b.p. : Br T pt. pt.
   | s.pp. : T⁽ᵖᵖ⁾ {pt.} {pt.} a. {pt.} {pt.} a. b. b.
   ]

Then ``s.12.`` belongs to the type with which ``s`` was declared, while ``s.21.`` belongs to its transpose.  As for fields, if any of the numbers goes above ``9``, then the suffix can start instead with ``..`` and the numbers be separated by additional periods, so that ``s.12.`` is equivalent to ``s..1.2.``.

Parameters of higher datatypes
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

When typechecking the type of a higher constructor, all the parameters in the context are made higher-dimensional.  We can see this by leaving a hole:

.. code-block:: none

   def W (A : Type) : Type ≔ data [
   | in. (a : A)
   | seg.p. (a : ?) : W⁽ᵖ⁾ A.2 ? ?
   ]

     ￫ info[I3003]
     ￮ hole ?0:
       
       A.0 : Type
       A.1 : Type
       A.2 : Type⁽ᵖ⁾ A.0 A.1
       ----------------------------------------------------------------------
       Type

The output type must be the higher-dimensional version of the datatype applied to these higher-dimensional parameters, here ``W⁽ᵖ⁾ A.2``.  The reason is that higher constructors are also available for the version of the datatype at a general bridge of types.  A sensible way to complete this definition is therefore

.. code-block:: none

   def W (A : Type) : Type ≔ data [
   | in. (a : A)
   | seg.p. (a0 : A.0) (a1 : A.1) (a2 : A.2 a0 a1) : W⁽ᵖ⁾ A.2 (in. a0) (in. a1)
   ]

As usual, indices behave differently from parameters: their values are specified by each constructor.  Thus, if ``A`` is instead an index, a constructor can use an ordinary ``A``, and belong to the version of the datatype at its reflexivity bridge:

.. code-block:: none

   def V : Type → Type ≔ data [
   | in. (A : Type) (a : A) : V A
   | seg.p. (A : Type) (a : A) : V⁽ᵖ⁾ (rel A) (in. A a) (in. A a)
   ]

Matching on higher datatypes
^^^^^^^^^^^^^^^^^^^^^^^^^^^^

A match against an element of a higher datatype must have a branch for each higher constructor, in which the constructor is written with the same suffix as in its declaration.  As when comatching against a higher coinductive type, the context is made higher-dimensional in such a branch:

.. code-block:: none

   def f (x : I) : I ≔ match x [
   | zero. ↦ zero.
   | one. ↦ one.
   | seg.p. ↦ ?
   ]

     ￫ info[I3003]
     ￮ hole ?0:
       
       x.0 ≔ 0 : I
       x.1 ≔ 1 : I
       x.2 ≔ seg. : I⁽ᵖ⁾ 0 1
       ----------------------------------------------------------------------
       I⁽ᵖ⁾ 0 1

(Here ``0`` and ``1`` are how the constructors ``zero.`` and ``one.`` are displayed.)  Note that the value given in such a branch must have the correct boundary, namely the values of the function being defined on the boundary of the constructor.  In this case, the boundary of the goal is ``f zero.`` and ``f one.``, which have been computed using the first two branches.  For this reason, the branches are always typechecked in the order that the constructors were declared, even if they are written in a different order.  We could complete this definition with ``seg.``, and then ``rel f (seg. : Br I zero. one.)`` would compute to ``seg.``.

When matching against an element of a higher-dimensional version of a higher datatype, there must be a branch for all instances of each constructor whose dimensions may be only *partially* specified.  For instance, a match against an element of ``Br I x0 x1`` requires two branches for ``seg``:

.. code-block:: none

   def f (x0 x1 : I) (x2 : Br I x0 x1) : Br I x0 x1 ≔ match x2 [
   | zero. ⤇ zero.
   | one. ⤇ one.
   | seg.1. ⤇ seg.
   | seg.p. ⤇ seg.2.
   ]

In the branch ``seg.1.``, the variable ``x2`` is itself the constructor ``seg.1.`` and the context is unchanged.  In the branch ``seg.p.``, ``x2`` has become a cube of variables, of which ``x2.2`` is the constructor ``seg.2.`` of the 2-dimensional type ``I⁽ᵖᵖ⁾``.

The boundaries of these branches make sense because a match against a variable can be applied to other values of that variable.  Any other match against a higher datatype, such as when the discriminee is not a free variable or there is an explicit motive, is instead wrapped in an auxiliary function that matches against a variable, which is then applied to the discriminee.  Thus, unlike for ordinary datatypes, such a match is not part of the case tree of the function being defined, and Narya emits a hint to this effect.  In addition, such a match must either be checked against a known type or be given an explicit motive (see :ref:`Explicitly dependent matches`).

Finally, although a higher datatype has versions in the direction ``e`` like any other type, currently its elements in dimensions involving ``e`` cannot be matched against.


Higher coinductive types
------------------------

By a "higher coinductive type" we mean a codatatype in which the *input* of a method is a higher-dimensional version of itself, dually to how a "higher inductive type" has constructors whose *output* is a higher-dimensional version of itself.  These higher dimensions can only be in directions of :ref:`Parametricity`, not in the direction ``e`` of :ref:`Higher Observational Type Theory` or in mixed dimensions involving it, because it is impossible to consistently define the transport and lifting of a higher coinductive type in the direction of HOTT.  Thus, in this section we assume ``option parametric p (rel, Br) ≔ 2``.

The simplest example of a higher coinductive type is the "amazing right adjoint" of the bridge type.  Applied to a concrete type like ``ℕ``, this has the Narya syntax:

.. code-block:: none

   option parametric p (rel, Br) ≔ 2

   def √ℕ : Type ≔ codata [
   | x .root.p : ℕ
   ]

Recall that a field name cannot contain internal periods.  This may appear to be an exception, but in fact the real name of the field here is actually just ``root``.  The suffix ``p`` is a marker indicating that it is a 1-dimensional field in the direction ``p``.  The argument ``x`` of this field is therefore a 1-dimensional "cube variable", as we can see by leaving a hole instead:

.. code-block:: none

   def √ℕ : Type ≔ codata [
   | x .root.p : ?
   ]
   
    ￫ info[I0100]
    ￮ hole ?0 generated:
      
      x.0 : √ℕ
      x.1 : √ℕ
      x.2 : √ℕ⁽ᵖ⁾ x.0 x.1
      ----------------------------------------------------------------------
      Type

Unsurprisingly, therefore, the field ``root`` can only be projected out of a higher-dimensional inhabitant of ``√ℕ``.  If we try to project it out of an ordinary element we get an error:

.. code-block:: none

   axiom x : √ℕ
   echo x .root
   
     ￫ error[E0801]
    1 | x .root
      ^ codata type √A has no field named root

The syntax for using a higher field is different from the syntax for defining it, however.  In the simplest case, when projecting from a 1-dimensional element, we replace the suffix ``p`` by ``1``:

.. code-block:: none

   axiom x : √ℕ
   axiom y : √ℕ
   axiom z : Br √ℕ x y
   echo z .root.1

   z .root.1
     : ℕ

Just as the higher-dimensional versions of an ordinary codatatype inherit fields of the same name, the same is true for higher codatatypes, but with a twist.  Namely, a 1-dimensional field like ``root`` induces *two* fields that can be projected out of a 2-dimensional version of ``√ℕ``, corresponding to the two directions of a square, and these are distinguished by different numerical suffixes.  For example, if we have

.. code-block:: none

   x22 : √ℕ⁽ᵖᵖ⁾ {x00} {x01} x02 {x10} {x11} x12 x20 x21

with ``x00`` through ``x21`` of appropriate types, then the two projectable fields of ``x22`` and their types are

.. code-block:: none

   x22 .root.1 : Br ℕ (x20 .root.1) (x21 .root.1)
   x22 .root.2 : Br ℕ (x02 .root.1) (x12 .root.1)

Unsurprisingly, these two fields are related by symmetry: ``x22 .root.2`` is equal to ``(sym x22) .root.1`` and vice versa.  To implement this equality, in fact ``x22 .root.2`` computes to ``(sym x22) .root.1``.  (I don't know of a principled reason for a computation of this sort to go in one direction rather than the other; the present direction was just easier to implement.)  Recall also that ``sym x⁽ᵖᵖ⁾ = x⁽ᵖᵖ⁾``, from which it follows that ``x⁽ᵖᵖ⁾ .root.1 = x⁽ᵖᵖ⁾ .root.2``.

In general, a 1-dimensional field like ``root`` induces *n* fields of an *n*-dimenional version of a higher codatatype, distinguished by numerical suffixes from 1 to *n*. A 2-dimensional field, defined in the ``codata`` declaration as ``.field.pp``, induces (*n*)(*n*-1) fields of the *n*-dimensional version of the type, distinguished by numerical suffixes consisting of pairs of digits each from 1 to *n*. For instance, when *n*\ =3 the six fields are ``.field.12``, ``.field.13``, ``.field.23``, ``.field.21``, ``.field.32``, and ``.field.31``. As in the 1-dimensional case, all six of these fields are permuted by the symmetry operations acting on the object being projected, and to implement this equality all six of them compute to ``.field.12`` of a symmetrized input.

If any of the numbers goes above ``9``, then the suffix can start instead with ``..`` and the numbers be separated by additional periods.  In other words, ``.field.12`` is equivalent to ``.field..1.2`` but in the latter notation ``1`` and ``2`` can also be multi-digit numbers.  Whereas, the twelfth field of a 12-dimensional version of a higher codatatype induced by a 1-dimensional field can be written ``.field..12``.

As a shorthand, if the field and the term are both 1-dimensional, so that there is only one possible suffix ``1``, then that suffix can be omitted.  In all other cases the suffix is required, since there are multiple fields that could be meant.  Thus the above ``z .root.1`` could equivalently be written as ``z .root``, but the above ``x22 .root.1`` cannot be written as ``x22 .root`` since there is also an ``x22 .root.2``.

When typechecking the type of a higher field in a `codata` definition, not only the argument variable but also all the *parameters in the context* are made higher-dimensional.  This is why we only defined ``√ℕ`` for a fixed constant type ``ℕ``: if we tried to define it with a parameter we would have trouble:

.. code-block:: none

   def √ (A : Type) : Type ≔ codata [
   | x .root.p : ?
   ]
   
    ￫ info[I0100]
    ￮ hole ?0 generated:
      
      A.0 : Type
      A.1 : Type
      A.2 : Type⁽ᵖ⁾ A.0 A.1
      x.0 : √ A.0
      x.1 : √ A.1
      x.2 : √⁽ᵖ⁾ A.2 x.0 x.1
      ----------------------------------------------------------------------
      Type

So we can't write ``A`` in this hole, since that would be interpreted as ``A.2``, which is not a (0-dimensional) type until it is instantiated with elements of ``A.0`` and ``A.1``.  Thus we see that ``√`` is not fully internalizable, as usual for an "amazing right adjoint".  This degeneration of the context is essential, however, for arguably the most important example of a higher coinductive type, namely the definition of fibrancy in :ref:`Higher Observational Type Theory` as encoded in a substrate of internal binary parametricity (see :ref:`HOTT inside parametricity`).  In addition, it can be internalized using discrete modal annotations; see :ref:`Higher codatatypes and discreteness`.

When comatching against a higher coinductive type, the context is also degenerated when defining values for the higher fields.  For instance:

.. code-block:: none

   def t (x:A) : √ℕ ≔ [
   | .root.p ↦ ?
   ]
   
    ￫ info[I0100]
    ￮ hole ?0 generated:
      
      x.0 : ℕ
      x.1 : ℕ
      x.2 : ℕ⁽ᵖ⁾ x.0 x.1
      ----------------------------------------------------------------------
      ℕ

If comatching against a higher-dimensional version of a higher coinductive type, you must give a clause for all instances of each field whose dimensions may be only *partially* specified.  For instance:

.. code-block:: none

   def f : Br √ℕ n₀ n₁ ≔ [
   | .root.p ↦ ?
   | .root.1 ↦ ?
   ]

     ￫ info[I3003]
     ￮ hole ?0:
      
      ----------------------------------------------------------------------
      ℕ⁽ᵖ⁾ (rel n₀ .root) (rel n₁ .root)

     ￫ info[I3003]
     ￮ hole ?1:
      
      ----------------------------------------------------------------------
       ℕ

In other words, ``Br √ℕ n₀ n₁`` behaves like a higher coinductive type itself, which has one *ordinary* field ``root.1`` and one *higher* (1-dimensional) field ``root.p``.  Similarly, instances of ``Br (Br √ℕ)`` are higher coinductive types with two ordinary fields ``root.1`` and ``root.2`` and one higher field ``root.p``, and so on.


Displayed coinductive types
---------------------------

In the *displayed coinductive types* of :ref:`Displayed type theory` (dTT), the *output* of a corecursive method is a higher-dimensional version of the codatatype.  One of the most basic examples is the definition of the type of semi-simplicial types from the `dTT paper <https://arxiv.org/abs/2311.18781>`_ (written here in Narya using ``option dtt``):

.. code-block:: none

   option dtt

   def SST : Type ≔ codata [
   | X .z : Type
   | X .s : (X .z) → SST⁽ᵈ⁾ X
   ]

Narya permits displayed coinductives and their generalization to other kinds of parametricity.  Some more examples can be found in the test directory `test/black/dtt.t <https://github.com/gwaithimirdain/narya/tree/master/test/black/dtt.t/>`_.
