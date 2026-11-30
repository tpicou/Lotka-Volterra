# Optimizing internal edges of the matching certificate

This strengthens the coefficient criterion in the paper's tree-and-chord section.
It does not resolve a new qualitative sign class. It gives a larger region in
which every positive trajectory converges to the positive equilibrium.

Use the paper's notation: the negative diagonal entries have magnitudes
`a_i`, the reciprocal tree has balancing weights `d_i`, the chord is `v -> u`,
and

\[
 h_{ij}=|A_{ij}A_{ji}|/(a_i a_j),\qquad
 \gamma=d_u A_{uv}^2/(4d_v a_u a_v).
\]

Choose a matching `M` on the tree path from `v` to `u`. Partition it into the
edges `E` incident to a chord endpoint and the remaining internal edges `I`.
Define

\[
 S(h)=\frac{(\sqrt{h+1}+1)^2}{h}.
\]

The improved sufficient condition is

\[
 \boxed{\quad\gamma<
       \prod_{e\in E}(1+1/h_e)\prod_{e\in I}S(h_e).\quad}
\]

The old test used `1+1/h_e` also at internal edges. The new factor satisfies
`S(h)>1+4/h`, so every internal edge gives a strict enlargement. This is the
optimal supremum for this fixed matching and block decomposition. It is not
asserted to be the optimal diagonal-stability criterion for the whole matrix.
Neither the equality case nor the complementary coefficient region is claimed
to be nonpermanent.

## Proof

Across an internal selected edge, multiply the balancing weights on its
source-side component by `s>1`. The isolated normalized two-coordinate block has
squared cross coefficient

\[
 q=h(s-1)^2/(4s).
\]

It is positive definite exactly when `q<1`. The positive upper root of
`h(s-1)^2=4s` is `S(h)`. For `s>=1` the exact factorization

\[
 (S-1)[4s-h(s-1)^2]=(S-s)[4+h(s-1)(S-1)]
\]

shows that `q<1` is equivalent to `s<S`. Thus the supremum of the permissible
factor from this edge is `S(h)`. Every smaller target factor is achieved by a
strict cut.

For an endpoint edge the factor entering the final chord block is
`s(1-q)=s-h(s-1)^2/4`. Completing the square gives its attained maximum
`1+1/h`, at `s=1+2/h`, as already proved in `ChordBalance.lean`.

Since the chosen edges form a matching, their two-coordinate blocks are
disjoint, except for the independent endpoint pivots of the chord block.
Choose each endpoint maximizer. Choose every internal `s_e<S(h_e)` sufficiently
close to its upper endpoint that the finite product still strictly exceeds
`gamma`. This is possible by continuity of a finite product and the displayed
strict inequality. Every internal block is positive definite; the two endpoint
pivots are positive; the remaining chord determinant is positive. Consequently
the weighted population-displacement quadratic form is positive definite.

The usual Volterra function
`sum_i d'_i (x_i-z_i-z_i log(x_i/z_i))` has compact sublevel sets in the positive
orthant and strictly negative derivative away from `z`. Along a positive
trajectory it bounds all coordinates above and away from zero. Global
continuation and the invariance principle give convergence to `z`.

## A rational example missed by both earlier tests

Take

\[
 A=\begin{pmatrix}
 -1&-1000&0&-4000\\
 1&-1&-1&0\\
 0&1&-1&-1000\\
 0&0&1&-1
 \end{pmatrix},\qquad r=(5001,1,1000,0)^T.
\]

The positive equilibrium is `z=(1,1,1,1)`. The reciprocal path has
`h=(1000,1,1000)`, balancing weights `(1,1000,1000,1000000)`, and `gamma=4`.
The best old matching bound is `2`. The equalized-cycle bound is less than
`441/200`: at `t_*=1/sqrt(2)`, each endpoint cut is less than `21/20` and the
internal cut is `2+sqrt(3)<4`, so
`t_*^2 product s_e(t_*) < (1/2)(21/20)^2 4=441/200<4`.

The new internal factor is `S(1)=3+2sqrt(2)>5`. Choose the rational strict cut
`s=5`, giving weights `D'=diag(1,1000,5000,5000000)`. For displacements
`(x,y,z,w)`, exact expansion gives

\[
 -(x,y,z,w)D'A(x,y,z,w)^T
 =(x+2000w)^2+10^6w^2+1000(y-2z)^2+1000z^2.
\]

This is strictly positive away from zero. The example therefore has global
convergence, despite lying outside both earlier sufficient regions.

## Verification scope

`Maths/SixSpeciesClassification/OptimalMatching.lean` checks the endpoint identity,
the exact internal iff, the existence of strict weights below the endpoint,
and the example's sum-of-squares identity and strict positivity. It imports
the prior `ChordBalance.lean` identities. The tree block decomposition, finite
product approximation and standard Lyapunov convergence implication are the
written proof above; they are not claimed as an end-to-end Lean ODE theorem.

The scalar and example module compiled with the pinned Lean 4.34.1 toolchain.
The root verification pass supplies the final source-closure, axiom and kernel
audit for the integrated tree.
