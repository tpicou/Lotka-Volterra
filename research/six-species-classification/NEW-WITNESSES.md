# Attracting boundary cycles beyond the five-species and relay families

**Theorem.** Each sign pattern in the verified witness manifests admits a compatible six-species Lotka–Volterra system with an asymptotically stable heteroclinic cycle on the boundary. Consequently it fails qualitative permanence. The same conclusion holds for any negative-diagonal six-species superpattern obtained by filling further zero entries with prescribed signs. Each listed example satisfies the two cycle conditions and avoids the four five-species motifs, the earlier six-species example and all 41 single-relay patterns.

Rows are recipients. An equilibrium on support \(I\) has zero coordinates outside \(I\) and satisfies \(A_{II}x_I=-r_I\). Its missing-species rates are \(\lambda_i=r_i+(Ax)_i\). Each record specifies rational \(A,r,z\), a cyclic sequence of supports, positive characteristic weights \(q\) and any additional diagonal Lyapunov weights. In the JSON, the bit of weight \(2^{i-1}\) represents species \(i\), starting at 1. A key in the weight dictionary encodes a support in the same way; weights follow increasing species order. [Original records](witnesses-original.json) · [Verifier](witness_faces.py)

## Verification of the connections

The verifier enumerates all simple directed cycles in the interaction pattern and checks that each has exactly one negative edge and that each diagonal entry is negative. Thus every principal minor of \(-A\) is positive, the nonnegative orthant has a compact absorbing set, and every coordinate plane has a unique solution of its resident linear equations. The full solution is checked against the supplied \(z>0\).

For each node \(I\) of the proposed cycle, the resident equilibrium coordinates are strictly positive. The resident Jacobian is \(\operatorname{diag}(x_I)A_{II}\). The coefficients of its characteristic polynomial are signed sums of its principal minors. Positivity of every leading Hurwitz determinant proves that the resident block is Hurwitz. Exactly one missing species \(j\) has a positive rate, all other missing rates are strictly negative, and the next support \(J\) gains precisely \(j\). Every lost species has strictly negative growth at \(J\). The face \(K=I\cup J\) is proper. These checks make the source hyperbolic and its unstable manifold one-dimensional. Its inward branch lies in the relative interior of \(K\).

The following alternatives establish that this branch converges to the target.

1. If \(A_{KK}\) is diagonally Lyapunov stable, strict saturation of \(J\) in \(K\) implies convergence to its equilibrium from every point in the relative interior of \(K\). This is Lemma 2.1 of Beldiman and Halanay.
2. Otherwise the verifier uses Lemma 3.2 from the same paper. It enumerates all feasible proper supports in \(K\), checks every missing-species rate in \(K\) is nonzero, and builds the invasion graph. For an arrow \(S\to T\), every gained species must have positive growth at \(S\) and every lost species negative growth at \(T\). A topological ordering proves acyclicity. The target is feasible, strictly saturated in \(K\), and diagonally Lyapunov stable on \(J\). Its equilibrium is therefore the only nonempty compact invariant set in the relative interior of \(J\). Lemma 3.2 gives convergence to the target throughout the relative interior of \(K\).

The sign test for diagonal Lyapunov stability checks a negative diagonal, nonpositive reciprocal products and absence of directed cycles of length at least three. When that test does not apply, the verifier checks the leading principal minors of \(-DA-A^\mathsf{T}D\) for a positive rational diagonal \(D\). The resulting rational inequalities verify positive definiteness by Sylvester's criterion. The identity is also tried. The supplied weights provide certificates without requiring a numerical semidefinite solver during verification. [Beldiman and Halanay, §§2–3](https://arxiv.org/html/2610.38374v3#S2) · [Hofbauer, Kon and Saito, condition (1.2)](https://www.cc.miyazaki-u.ac.jp/konr/pdf/Hofbauer_Kon_Saito_2008_JMB.pdf)

## Attraction and robustness

There is exactly one positive characteristic entry in each row and in each changing species column. Every remaining column belongs to a species resident throughout the cycle and is deleted. The cycle is simple, hyperbolic and internally stable, and hence asymptotically stable in the boundary by Proposition 2.3. Ordering its changing columns by the invaders around the cycle, the verifier constructs \(C\) from its actual equilibrium rates and checks \(-Cq>0\) entry by entry for the listed \(q>0\). Hofbauer's attraction theorem with \(p=-q\) proves asymptotic stability in the full orthant. The relative basin contains strictly positive initial states. Along such attracted trajectories the least population tends to zero, since it is zero everywhere on the compact boundary cycle. This contradicts permanence. [Beldiman and Halanay, §2](https://arxiv.org/html/2610.38374v3#S2) · [Hofbauer (1994)](https://www.sav.sk/?doc=journal-list&journal_article_no=1352&lang=en&part=article_response_page)

For small coefficient perturbations the interior and resident equilibria persist by nonsingularity. Hyperbolicity, all external signs and the characteristic inequalities are strict. A local inward unstable branch in the union face varies continuously; an initial point on the original branch reaches a small trapping neighborhood of the target sink in finite time. Its continuation enters a corresponding trapping neighborhood of the continued sink. Positive solutions on these branches remain in the required coordinate faces. This argument applies simultaneously to the finitely many edges. Each zero entry can therefore be filled by a sufficiently small coefficient of either prescribed sign. For the resulting nonpermanence it suffices to use the bounded positive orbits attracted to the continued cycle.

## A worked realization

Record 2088412 has thirteen off-diagonal interactions, equilibrium \(z=(53,10,14,57,15,51)\), and \(r=(-1339,-1678,174,1693,455,797)\). Its cycle and invaders are

\[
1234\xrightarrow{6}1246\xrightarrow{5}1456\xrightarrow{3}1356
\xrightarrow{2}1235\xrightarrow{4}1234 .
\]

The five union-face graphs have respectively \(18,13,20,13,18\) vertices and \(62,35,80,32,62\) edges, each with a topological ordering. With \(q=(23,100,7,5,20)\), the exact entries of \(-Cq\) are

\[
\frac{55403815}{29241},\quad\frac{11259730}{969},\quad
\frac{19929748}{17647},\quad\frac{10600946}{205},\quad\frac{199904815}{29241}.
\]

## Two ten-arc obstructions

N1 and N2 supply smaller sign patterns with fully certified realizations. Each has ten off-diagonal arcs and five saddle equilibria. The exact data are specified separately; the verifier checks their dynamics again after the edges have been removed. N1 retains the support sequence displayed above. N2 uses

\[
1346\xrightarrow{5}1356\xrightarrow{2}1256\xrightarrow{4}2456
\xrightarrow{3}2346\xrightarrow{1}1346.
\]

For each witness three connections follow from full-face diagonal Lyapunov stability. The remaining two use the invasion graph on the union face and diagonal Lyapunov stability on the resident target. N1's two graph certificates have 18 and 13 vertices, with 62 and 32 edges. N2's have 12 and 13 vertices, with 28 and 31 edges. For these two systems all diagonal Lyapunov tests follow from the qualitative sign criterion. The minimum strict margin in \(-Cq\) is \(63009286/263681\) for N1 and \(2130271/7353\) for N2. [Ten-arc records](witnesses-pruned.json)

Lean independently checks each positive interior equilibrium and all ten boundary equilibria from the two rational interaction matrices. It checks exactly one positive absent-species rate per node, strictly negative rates for every other missing species, the cyclic gains and losses, strict saturation of the targets in the proper union faces, and every strict \(Cq<0\) inequality. For each matrix a second theorem verifies the exact solution and missing-species rates on all 64 coordinate planes, including infeasible planes. Every principal determinant of \(-A\) is positive. The resident Hurwitz inequalities hold at every node. Six full union faces and all ten resident targets pass the structural diagonal Lyapunov test. On the four other union faces, Lean checks completeness of the tabulated feasible proper supports, the nonzero transverse growth rates and the increase of a supplied ranking along every possible invasion arrow. All four theorems use ordinary kernel reduction. The passage from these finite hypotheses to existence of the connecting orbits and attraction uses the analytic theorems cited above. [Node and characteristic inequalities](../../Maths/SixSpeciesClassification/NewWitnesses.lean) · [Face and invasion-graph checks](../../Maths/SixSpeciesClassification/NewWitnessFaces.lean)

The verifier separately tries every injection of the five-species motifs and every permutation of the previous six-species seed and relay patterns, requiring all their specified signed edges. The five original realizations together produce 25 verified connections and N1 and N2 give ten further connection certificates. The discovery sample identifiers have no mathematical role.

~~~sh
python research/six-species-classification/witness_faces.py
python research/six-species-classification/witness_faces.py --details
~~~
