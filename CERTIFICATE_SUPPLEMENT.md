# An explicit rational isometry and two short rank certificates

This supplement records the additional exact calculations incorporated in manuscript version 1.2. The main counterexample theorem and all eighteen Lean modules remain unchanged from version 1.1; the extra matrix identities do not enlarge the closed Lean target's verification claim.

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

The constant and alpha components stay at the same cubic place. The beta and alpha-beta components move in opposite directions. A relative unit of type `j` has a profile depending on `theta_(i+epsilon*j)` in its own character component; these shifts therefore match the plus and minus profiles. The manuscript's saturation argument extends that matching from the displayed units and fourth powers to every unit.

`orthogonal_map.json` stores the complete integer numerator of `T`, its denominator four, and the coordinate order. The additional checker verifies exact orthogonality, exact order three, preservation of the all-ones vector, and the transfer of all twelve basis vectors of the four character spaces. These exact finite matrix checks supplement the existing general Lean construction.
