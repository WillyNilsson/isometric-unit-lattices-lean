# An explicit rational isometry and two short rank certificates

The exact calculations introduced in manuscript version 1.2 are now accompanied by Lean proofs in version 1.3. All eighteen original Lean modules remain unchanged. Six new modules prove the matrix identities, identify the matrix with the actual full-unit-lattice matching, and prove equality of the actual number-field regulators.

## The finite rank certificates

Let `M+` and `M−` be the eleven-by-eleven matrices obtained by interpreting the manuscript's character strings as rows of zeros and ones, in their printed order. As integer matrices their determinants are

\[
\det M_+=5,\qquad \det M_-=-23.
\]

Both determinants are odd. Reduction modulo two therefore gives an invertible matrix in each case. This is a separate calculation from the existing XOR elimination and exhaustive subset-product test. The additional checker computes these integers by fraction-free elimination; it obtains the data from `paper.tex`.

These are determinants of character matrices. They are not regulators and do not claim that the eleven units form an integral basis by themselves. Their role in the proof is to show that the containing subgroup covers the full unit group modulo squares. The fourth-power containment and Dirichlet rank then remove all remaining cosets.

## The rational orthogonal map

Use the coordinate order `(i,a,b)` with `i=0,1,2` and `(a,b)=(0,0),(0,1),(1,0),(1,1)`. A bit one means a negative square-root sign. Put

\[
v_0=(1,1,1,1)^t,\quad
v_\alpha=(1,1,-1,-1)^t,\quad
v_\beta=(1,-1,1,-1)^t,\quad
v_{\alpha\beta}=(1,-1,-1,1)^t.
\]

Define the four-by-four matrices

\[
A=\tfrac14(v_0v_0^t+v_\alpha v_\alpha^t),\quad
B=\tfrac14v_\beta v_\beta^t,\quad
C=\tfrac14v_{\alpha\beta}v_{\alpha\beta}^t.
\]

Let `S` act on the three cubic places by `(Sx)_i=x_{i+1}`, with indices modulo three. In the indicated coordinates, the manuscript's map from the plus lattice to the minus lattice is

\[
T=I_3\otimes A+S\otimes B+S^2\otimes C.
\]

The matrices `A,B,C` are mutually orthogonal projections whose sum is the identity. Consequently `TᵗT=I` and `T³=I`. Its action on the beta character space is a nontrivial three-cycle, so its order is exactly three. It fixes the all-ones vector and hence preserves the zero-sum hyperplane containing the unit lattices. All entries belong to one quarter of the integers.

The constant and alpha components stay at the same cubic place. The beta and alpha-beta components move in opposite directions. Version 1.4 makes the embedding convention explicit: if `φ_j` restricts to `σ^(-2j)` on the cubic field and maps the plus radical to the minus radical, then `τ_-,i ∘ φ_j = τ_+,i-2j = τ_+,i+j` on the plus quadratic subfield, with the same sign indices. This equality holds on both generators, so it transfers the coefficients and radical of every relative unit. The log profile in character `j` therefore shifts by `S^j`. The saturation argument then gives the full unit lattices.

`orthogonal_map.json` stores the complete integer numerator of `T`, its denominator four, and the coordinate order. The additional checker verifies exact orthogonality, exact order three, preservation of the all-ones vector, and the transfer of all twelve basis vectors of the four character spaces. These exact finite matrix checks complement the new Lean matrix certificate and its proved link to the original general construction.


## Formal bridge and regulator equality in version 1.3

`Twin.Explicit.action_matrix` identifies the real cast of the exact rational matrix with the original Fourier/alignment coordinate map. `Twin.Explicit.matrix_maps_all_units` uses the proved saturation theorem to transport every algebraic-integer unit. `Twin.Explicit.matching_coordinates` identifies the same matrix with the actual ambient linear isometry. The closed target `degree_twelve_explicit_counterexample` combines these facts for the constructed fields and includes equality of `NumberField.Units.regulator`.

The regulator argument is formalized in `Twin.RegulatorInvariant.regulator_eq`. For a totally real field of degree n+1, the absolute augmented determinant of n unit log rows and a row of ones is (n+1) times the family regulator. A full logarithmic transport matrix that fixes ones and has determinant of absolute value one preserves this determinant. A positive family regulator is a positive integer multiple of the field regulator by Mathlib's subgroup-index formula. Transport fundamental families in both directions to obtain both inequalities. `Twin.Explicit.model_regulators` supplies the transport hypotheses from the full-unit theorem for the actual radical models.

Dedekind zeta function and class-number equality remain written statements with their separate scope recorded in `CLAIMS.json`.
