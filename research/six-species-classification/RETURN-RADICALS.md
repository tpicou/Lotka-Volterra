# Zero growth on a return edge and bounds for directed rings

The certificate combines the paper's return-edge criterion with exact lower bounds for the sharp circuit denominator in [the two-outsider ring argument](PAIR-CYCLES.md). Each class has an independently regenerated list of rooted cycles. The manifest marks unions of endpoint supports intersecting every possible directed Hamiltonian itinerary in the root.

## Enlarging a coordinate plane at the same point

Suppose a proposed occupation law has strictly positive masses at exactly the supports in \(V\). For every species \(i\) in the protected endpoint union \(E\), its mean growth is zero. If it is missing at a single vertex, its rate at that vertex must be zero because it has zero growth at all the others. If every missing-vertex rate of \(i\) is known to be nonpositive, all those rates must be zero. A known strictly positive rate in either situation rules out the occupation law.

At a vertex with resident support \(S\), add the newly certified zero-rate species to form \(T\). The original equilibrium \(y^S\) has zero coordinates outside \(T\) and zero growth on \(T\). Since \(M_{TT}\) is nonsingular, this is the unique equilibrium on the coordinate plane indexed by \(T\). Every added species still has zero abundance. The checker uses the larger index set in the inverse-block identity \(z_{T^c}=(M^{-1})_{T^c,T^c}\lambda_{T^c}\), the two-outsider and condensed-cycle bounds, or a matrix certificate valid for all positive full equilibria and nonnegative mass weights. All calls deriving strictly positive resident deletion rates take place on the original supports.

If \(T\) is the full set of species then the point must equal the positive interior equilibrium. This contradicts its zero coordinate on the original proper face. Two enlarged sets that coincide give the same point by uniqueness, so the checker can combine their masses and retain their rate signs.

## A positive crossing and its gain substitution

Write \(D=\det M\), \(G=\operatorname{adj} M\), and \(D_{ij}=\det M_{\widehat{i,j},\widehat{i,j}}\). For the directed edges \(i\to j\) of a loss-to-gain ring, the target inequality is
\[
J=\prod_{i\to j}G_{ij}
<
\prod_{i\to j}\left(\sqrt{G_{ii}G_{jj}}+\sqrt{D D_{ij}}\right).
\]
The local square inequality requires \(G_{ij}>0\) on every realized loss-to-gain edge. This follows from \(z_i=-a\ell+b g>0\) with \(a>0,\ell\ge0,g>0\), where \(b=G_{ij}/D\). It holds as well on each condensed edge with that losing species absent from the entire virtual support.

For the selected crossing, the verifier removes positive monomial factors and factors of the form \(1+cx\) with \(c>0\). The sign condition then has the form \(Ax-B>0\) or \(A-Bx>0\), where \(A,B\) have positive coefficients and omit \(x\). In the first case write \(x=(B+v)/A\); in the second write \(x=A/(B+v)\). In both cases \(v>0\) ranges over values covering every original realization with positive crossing. The determinant inputs are multilinear. Multiplying each transformed input by the common positive denominator preserves the ring comparison because both sides are homogeneous of degree equal to the length of the ring.

## Exact allocation of the mixed radicals

The product using only the first radical in every factor is \(U=\prod_i G_{ii}\). Each nonempty subset \(I\) of edges gives one term \(\sqrt{L_I R_I}\), with
\[
L_I=\prod_{i\to j\in I}D\prod_{i\to j\notin I}G_{ii},\qquad
R_I=\prod_{i\to j\in I}D_{ij}\prod_{i\to j\notin I}G_{jj}.
\]
Their coefficients are all nonnegative. The target is the polynomial consisting of the positive coefficients of \(J-U\). For a needed term \(h g^m\), allocate \(a g^u\) from \(L_I\) and \(b g^v\) from \(R_I\) with \(u+v=2m\) and \(h^2\le ab\). These coefficient budgets are debited after every allocation. For a fixed \(I\), finite Cauchy–Schwarz bounds the square of the sum of the allocated target terms by \(L_I R_I\). The verifier covers each target coefficient and checks that \(U-J\) has a strictly positive remaining coefficient. This proves the strict inequality for every allowed positive gain realization.

## Replay and formalization

Run `python check_return_radicals.py --scope-command /path/to/AnchorScopes.exe` in this directory. The verifier regenerates the roots and their components, checks each marked edge union against all positive-mass subfamilies, and replays the ring pivots using integer polynomial arithmetic. Controls exercise zero growth at protected and unprotected coordinates and an explicit comparison that fails the radical bound. The row identifiers, marked edges and gain pivots appear in `return-radical-proofs.tsv`.

The module `Maths.SixSpeciesClassification.ReturnRadicals` verifies finite radical allocation, the two zero-rate implications and preservation of the plane equations. The existing pair-cycle module proves the local square bound. The cycle enumeration and polynomial certificates are checked by the public executables described above.
