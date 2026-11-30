# Fast resident species and short boundary cycles

## Reversing a scalar elimination

Write the interaction matrix, in a chosen order, as
\[
 \begin{pmatrix}D&b\\c^\mathsf T&-d\end{pmatrix},\qquad d>0.
\]
The matrix on the remaining species after eliminating the last resident is \(B=D+bc^\mathsf T/d\). Suppose \(B\) has a realization with a positive equilibrium and an attracting simple boundary cycle whose connections run to hyperbolic sinks in their union faces and whose characteristic matrix has a strict attraction certificate. Then the displayed sign matrix also has such a realization.

Indeed, on the graph \(w=L+c^\mathsf T x/d\), take the old-species intrinsic vector to be \(r-bL\) and the last equation to be \(\epsilon\dot w=w(dL+c^\mathsf T x-dw)\). The per-capita equations on the critical graph reduce to \(r+Bx\). Choose \(L\) so the graph is positive on a compact neighbourhood containing the cycle and at its positive equilibrium. The fast normal eigenvalue is \(-dw<0\). The relay lemma preserves hyperbolicity, connections in invariant faces and the strict attraction inequalities. Strict inequalities and the face-sink continuation also permit sufficiently small additional signed interactions. [Relay lemma and proof](RELAYS.md)

Iterate the construction in reverse elimination order. A previously chosen positive scaling of a slow equation multiplies both its row of \(D\) and its entry of \(b\). The next scalar row has its own adjustable time scale. All off-diagonal signs in the final graph are the prescribed ones. Each elimination pivot is negative when \(-A\) is a P-matrix, by the principal-minor ratio. This argument requires a strict attracting cycle at the last reduced system. A directed cycle in an invasion graph alone is insufficient.

## Two nine-interaction patterns with three boundary saddles

Order the species \(u_0,u_1,u_2,w_0,w_1,w_2\). Put \(-1\) on the diagonal. For \(a=(1,1,-1)\) or \(a=(-1,-1,1)\), set \(A_{u_i,w_i}=4a_i\) and \(A_{w_i,u_i}=-7a_i\). The only other interactions form the resident cycle \(w_0\to w_1\to w_2\to w_0\), with successive coefficients \(-3,3,3\). These graphs are distinguished by the number of positive entries directed from the central triangle to its leaves. Their nonzero cycles are the three predator–prey pairs and the resident triangle, each with one negative arc.

Eliminate \(w_2,w_1,w_0\). The pivots are \(-1,-1,-28\), and both patterns produce
\[
B=\begin{pmatrix}-2&-9&3\\3&-2&-9\\-9&3&-2\end{pmatrix}.
\]
Take \(r=(2,2,2)^\mathsf T\). The positive equilibrium is \((1/4,1/4,1/4)^\mathsf T\). At each unit axial equilibrium the next species grows at rate \(5\) and the preceding one declines at rate \(7\). The target is strictly saturated and its two-species face admits a diagonal Lyapunov function. Thus the inward unstable branch at each axis runs to the next axis. Each row of the changing-species characteristic matrix has sum \(-2\). The standard simple-cycle stability criterion gives asymptotic attraction, and the preceding scalar lifts give an attracting three-saddle cycle on the six-species boundary. An independent differential-inequality proof exhibits explicit time scales and an open set of positive states where the least abundance tends to zero. [Explicit six-species trapping region](SCHUR-TRAP.md) · [Exact arithmetic](fast_obstructions.py)

## A nine-interaction pattern with four saddles

The matrix for F1 and its reduced growth vector are in the exact checker. Eliminating species 6 and 5 gives
\[
B=\begin{pmatrix}
-9&128&0&4096\\0&-257&0&-8192\\-16&256&-1&8256\\0&0&-64&-1
\end{pmatrix},\qquad r=(-51871/256,408,-3251/8,1)^\mathsf T.
\]
All principal minors of \(-B\) are positive. The graph of positive off-diagonal entries is acyclic. In a topological order, discard negative inputs and use scalar logistic comparison successively to obtain a compact absorbing set on every face. These two properties replace the sign hypothesis (C1) in the proof of Beldiman and Halanay’s connection lemma. Specifically, they give compact absorption, unique resident means and uniqueness of the saturated equilibrium. With nonzero boundary rates, an acyclic invasion graph orders the boundary Morse sets. Infeasibility excludes interior limit points, and the endpoint time averages identify the strictly saturated target. Its resident Lyapunov function yields convergence to that equilibrium. These are the steps of the published proof. [Connection lemma, proof of Lemma 3.2](https://arxiv.org/html/2610.38374v3#S3)

The four equilibria have successive resident supports \(12,14,34,23\). The positive full equilibrium is
\[
(234792545/2560166144,\ 11071064/10000649,\ 2462473/160010384,\ 150757/10000649).
\]
Two connections follow directly from full-face diagonal Lyapunov functions. For the other two the union-face invasion graphs have four and five feasible proper supports, respectively, and both admit a topological order. All four resident blocks are Hurwitz. In invader order \(4,3,2,1\), the positive vector \(q=(4,5,1,6)\) gives \(Cq<0\) in every row. This proves attraction for the reduced system, and reversing the two scalar eliminations proves the six-species obstruction. Each of T1, T2 and F1 is edge-minimal by the complete eight-interaction classification and the signed-embedding check. [Exact matrices and verification](fast_obstructions.py) · [Sign patterns](new-obstructions-fast.tsv)

## A ten-interaction pattern with four saddles

For F2 take
\[
A=\begin{pmatrix}
-1&0&0&0&0&-96\\0&-1&0&0&0&192\\0&0&-1&32&0&-512\\
0&0&0&-1&48&0\\64&-32&0&-192&-1&0\\0&0&6&0&1&-1
\end{pmatrix}.
\]
Eliminating species 6 and 5 gives
\[
B=\begin{pmatrix}
-6145&3072&-576&18432\\12288&-6145&1152&-36864\\
-32768&16384&-3073&98336\\3072&-1536&0&-9217
\end{pmatrix}.
\]
Set the positive equilibrium to \(z=(86,462,2,5)\), giving \(r=-Bz=(-981802,1964238,-5236894,491525)\). The positive arcs of \(B\) contain a mutualistic pair. All principal minors of \(-B\) are strictly positive, which gives compact absorption for the reduced system and every principal subsystem by the Lotka–Volterra dissipativity criterion. This implication is stated explicitly in the proof of Garay and Hofbauer’s Theorem 11.6. [Garay and Hofbauer, 2003](https://homepage.univie.ac.at/josef.hofbauer/03sima_galf.pdf)

The resident supports are \(12,14,34,23\) in that order. Each union face has an acyclic graph of feasible proper supports, with respectively \((5,7),(4,4),(5,6),(4,4)\) vertices and edges. The target resident blocks on \(12,14,23\) have strict diagonal Lyapunov weights \((4,1),(1,6),(128,9)\), respectively. The fourth block on \(34\) is triangular with negative diagonal. Thus all four unstable branches lead to the next equilibrium by the union-face argument. In expander order \((4,3,2,1)\) the vector \(q=(1,3,53,281)\) gives the four strict entries of \(Cq\),
\[
-95701/12289,\quad -43799892/15361,\quad -913772/439,\quad -15882645/9217.
\]
Lean checks the two Schur eliminations, the reduced positive equilibrium, a compatible lifted equilibrium with both fast abundances equal to one million, all four support and invasion sign vectors, and the four displayed characteristic margins. Reversing both fast eliminations gives the attracting cycle in a six-species realization. Small signed additions to its interaction matrix preserve the counterexample. Each of the \(2^{10}-1=1023\) proper signed subpatterns, obtained by retaining any strict subset of its ten interactions, classifies as qualitatively permanent. This verifies inclusion-minimality. [Lean certificate](../../Maths/SixSpeciesClassification/FourSaddle.lean) · [Exact checker](fast_obstructions.py) · [Sign matrix](new-obstructions-fast.tsv) · [Classification rule](classify.py)

### Finding the four changing abundances

Suppose each saddle has precisely two missing species, the expander \(g\) and the contractor \(l\), and the maps \(g\mapsto l\) form a single cycle on the changing species. Put \(K=(-B)^{-1}\), and at each saddle let \(D=(K_{\{g,l\},\{g,l\}})^{-1}\). If \(z>0\) is a proposed interior equilibrium, the two missing rates equal \(D(z_g,z_l)^\mathsf T\), in the same index order. Write \(\alpha=D_{gg}>0\), \(\delta=D_{ll}>0\), \(c=-D_{lg}\), \(b=-D_{gl}\). Strict contraction of species \(l\) requires \(c>0\). Set
\[
u=\frac{\delta z_l}{c z_g},\qquad v=\frac{bc}{\alpha\delta}<1,\qquad
G=\prod\frac{c}{\delta}=\prod\frac{c}{\alpha},\qquad W=\prod(1+\sqrt{1-v}).
\]
The two products for \(G\) agree because \(\alpha/\delta=K_{ll}/K_{gg}\) and the diagonal factors telescope. Then \(\prod u=1/G\). In the range \(0<u<1\), the ratio of contraction to expansion at this saddle is \((c/\alpha)(1-u)/(1-vu)\). The identity
\[
1-vu-(1+\sqrt{1-v})^2u(1-u)
=\big(1-(1+\sqrt{1-v})u\big)^2
\]
shows that the product of the contraction-to-expansion ratios cannot exceed \((G/W)^2\). Conversely if \(G>W\), for a cycle of length \(m\) set \(u=(W/G)^{1/m}/(1+\sqrt{1-v})\) at each saddle. These values have the required product. They determine consistent positive equilibrium coordinates up to a common scale. Since \((1-u)/(1-vu)\) decreases strictly in \(u\), its value is larger than \(1/(1+\sqrt{1-v})\) in each row. The contraction product exceeds one. This arithmetic criterion tests the missing rates. The resident-support feasibility, Hurwitz inequalities and actual connecting trajectories require their own checks, as carried out for F2.

## What excludes further three-saddle examples of the same type?

Consider any strongly connected six-species sign pattern avoiding the listed obstructions. No realization can have a three-node invasion cycle in which the same three species are resident throughout and each node adds a different single resident. This excludes the itinerary even if the losses have zero invasion rate.

To see this, normalize the negative diagonal to \(-1\) by positive row scaling, which preserves equilibria and invasion signs. Put \(M=-A\). Let \(R\) be the three common residents and let \(i,j,k\) be the changing species in cyclic loss order. Set
\[
 D=\det M_{RR},\qquad P_i=\det M_{(R,i),(R,i)},\qquad H_{ij}=\det M_{(R,i),(R,j)} .
\]
Use the same ordering of \(R\) in every row and column list. All \(P_i,D\) are positive. Eliminate the resident equations. The reduced diagonal entry of \(M\) is \(P_i/D\) and its \(ij\) entry is \(H_{ij}/D\). If \(v_i>0\) is the abundance of the sole changing resident at its node, nonpositive growth of \(i\) at the next node gives \(P_i v_i\le H_{ij}v_j\). Thus all three off-diagonal factors are positive and
\[
 P_iP_jP_k\le H_{ij}H_{jk}H_{ki}.
\]
For each maximal obstruction-free host, expand the minors in independent nonnegative off-diagonal magnitudes. Let \(H^+\) keep just the positive-coefficient terms. The polynomial \(P_iP_jP_k-H^+_{ij}H^+_{jk}H^+_{ki}\) has constant coefficient one and all other coefficients nonnegative, for every choice of \(R\) and cyclic orientation. The checker verifies those coefficient statements directly by the determinant expansion. This gives a strict inequality in the opposite direction, also when arbitrary arcs of the host are deleted. The complete enumeration of maximal hosts extends the result to every obstruction-free strong pattern. The two actual three-saddle examples fail this polynomial exclusion as positive controls. Cycles with a different number of changing species, different supports, or other recurrent dynamics require additional arguments. [Polynomial checker](triangle_minors.py) · [Maximality proof and lists](FRONTIER.md)
