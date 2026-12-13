# AI source review of the regulator argument

Reviewed on 13 December 2026 by a separate ChatGPT agent within the same working session, after both new regulator modules compiled. This is an AI cross-review, not human or external peer review. The separate kernel-replay receipt supplies the formal validation status.

The review inspected `Twin/RegulatorInvariant.lean` and `Twin/Regulator.lean` and found no hidden assumption, sign, multiplicity or orientation gap:

- The augmented matrix contains unit-log rows. Transport by the coordinate matrix M therefore acts on the right as its transpose; M times the constant vector equals the constant vector, preserving the first row.
- The augmented determinant identity uses the actual family regulator. Its absolute value and the positive field-degree factor cancel correctly.
- Both inequalities between the field regulators use the positive integer subgroup index of transported genuine fundamental units. Regulator equality and a lattice covolume identity are not assumed as hypotheses.
- The backward hypothesis has the same matrix direction and supplies surjectivity of the full unit-log image. The model specialization obtains both quantifiers from `matrix_maps_all_units`.
- Reindexing every coordinate by the same equivalence preserves the determinant. Total reality supplies multiplicity one for every infinite place.

The closed `degree_twelve_explicit_counterexample` has no mathematical hypotheses and includes equality of `NumberField.Units.regulator` for the actual constructed fields. Dedekind zeta function and class-number equality retain their written-only scope.

## Reviewed source digests

- `Twin/RegulatorInvariant.lean`: `7cff7615b6ab85d23d58bfdc7f9b369ef7f5da3360814800c3fab71647fd968d`.
- `Twin/Regulator.lean`: `9e1ae40ccd708ebb489747a911d1aeb5ab551cfd567e66d29fa80898ca6e2507`.
