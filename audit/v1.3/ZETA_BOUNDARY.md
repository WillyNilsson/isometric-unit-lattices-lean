# Remaining zeta and class-number formalization

The version 1.3 closed target proves regulator equality for the actual constructed fields. It does not assert Dedekind zeta function or class-number equality. Those two conclusions retain the manuscript's written proofs.

The written zeta argument uses the three quadratic intermediate fields of each biquadratic extension. The Klein-group permutation-character identity gives

\[
\zeta_{K_\epsilon}\zeta_F^2
  =\prod_{j=0}^2\zeta_{E_{\epsilon,j}}.
\]

The matched intermediate fields then give equality of the two zeta functions. The argument includes the ramified Euler factors through Artin formalism. Arithmetic equivalence gives equal discriminants; equal regulators and the analytic class-number formula then give equal class numbers, with the same roots-of-unity factor because both fields are totally real.

## Available formal foundation

The pinned Mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its [`NumberField/DedekindZeta.lean`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/NumberField/DedekindZeta.lean) defines the real-variable Dedekind zeta series and its residue expression, and proves `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`. The residue expression uses the actual regulator, class number, discriminant and torsion order.

The source review did not locate an arithmetic-equivalence, Artin/Brauer factorization, or Gassmann-to-zeta theorem in the pinned NumberTheory and RepresentationTheory trees. The closed regulator theorem therefore does not obtain zeta or class-number equality from an existing formal arithmetic-equivalence theorem.

## Missing bridge

A complete formalization of the remaining written conclusions must establish the zeta identity for these actual biquadratic fields, including its ramified factors, and the discriminant consequence needed by the class-number formula. One route is a general Artin-factorization development; another is a direct proof from prime-ideal norm counts and explicit discriminants. A conditional theorem taking zeta equality or discriminant equality as an input would not close this gap for the concrete fields.

No such premise was inserted into the version 1.3 closed theorem. The new regulator proof uses the already proved full-unit transport, augmented logarithmic determinants and the integer subgroup-index formula. It is independent of the written arithmetic-equivalence argument.
