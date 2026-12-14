# Palomar feasibility at the source baseline

## Decision

Do not send this source directly to Palomar. The scientific statement is suitable for a closed challenge, but the committed project does not meet the currently pinned repository and toolchain requirements. The preparation leaves all scientific sources unchanged and makes no unverified migration.

The supervisor supplied policy commit 948d98a183daabdf3936c9524d3900ebe896d790 and pipeline commit e54accd4d2753bddebc7a485cad6f6ca73ec6df5. The relevant official entry points are [how to submit](https://palomar-registry.org/how-to-submit) and [submission instructions](https://submit.palomar-registry.org/llms.txt). The accompanying JSON records the file-by-file scan.

| Requirement | Current evidence | Consequence |
| --- | --- | --- |
| Minimum Lean v4.35.0-rc2 | Source pins Lean v4.34.1 | Select a permitted new toolchain and compatible allowlisted Mathlib pin, then reverify. |
| Module command in every regular committed Lean file | 21 of 24 authored Lean files lack it | A declaration-visibility migration is needed across the substantive source, including files used only indirectly. |
| At most 10,000 physical lines per Lean file | Maximum is 189 | This size guard is already satisfied. |
| Challenge at most 1,000 lines and 100 KiB | No Challenge package created | The core statement is small; measure the final compiled Challenge. |
| Challenge transitive imports limited to allowed libraries | Existing target imports Twin | Restate the proposition with allowed Mathlib-only imports; keep project code in Solution dependencies. |
| Full pinned PalomarSubmission workflow | No run | Local compilation or a comparator alone is insufficient. |
| Honest source and licensing record | Manuscript has prior CC BY 4.0; source repository has no license grant | Resolve the source-deposit license and report the existing manuscript license separately. |

A thin wrapper around this repository does not remove the module and line-size checks on declared substantive source repositories. Adding module tokens mechanically may change declaration visibility and is not evidence that the project compiles. The three existing modern module files already use explicit public imports and exported declarations.

## Bounded follow-up

Use the project-free degree_twelve_counterexample statement as the primary challenge. It already expands the real fields, degree, nonisomorphism, full units and ambient isometry using standard Mathlib definitions. The stronger regulator and exact-matrix results can remain explicitly documented solution extensions, or be included only after a fully matching challenge proposition is checked. Avoid a comparator that silently weakens the central full-lattice claim.

The next separate branch must select actual allowed pins, migrate and rebuild every substantive module, re-audit the closed targets and their imported axioms, provide matching Challenge/Solution with comparator.json and formalization.yaml, and pass the pinned reusable workflow in full mode under execution_profile palomar-standard-v1. The source record must distinguish that new port from the original verified editions.

No comparator configuration, formalization manifest or workflow success has been invented in this preparation. No external intake has been attempted.
