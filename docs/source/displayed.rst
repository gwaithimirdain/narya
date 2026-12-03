Displayed type theory
=====================

The combination of options

.. code-block:: none

   option parametric d ≔ 1 (external)
   option modal ≔ tconn (discrete ≔ d)

is closely related to `displayed type theory <https://arxiv.org/abs/2311.18781>`_ (dTT), and as such can be selected with the single command

.. code-block:: none

   option dtt

The primary differences between Narya with ``option dtt`` and the original dTT of the paper are:

1. Narya has symmetries, which in particular (as noted in the paper) seems to be required for many things, including working with ``SST⁽ᵈ⁾`` (see :ref:`Displayed coinductive types`).
2. Display (i.e. unary parametricity) in Narya computes only up to isomorphism, and in the case of ``Type`` only up to retract up to isomorphism, whereas in the dTT paper it computes definitionally.
3. (A syntactic difference only) Generic degeneracies in Narya must be parenthesized, so we write ``A⁽ᵈ⁾`` instead of ``Aᵈ``.
