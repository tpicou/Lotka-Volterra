# No bounded list of forbidden signed subgraphs for qualitative permanence

For every integer $k\ge1$, there is a strongly connected Lotka–Volterra sign pattern with negative diagonal such that

1. every simple directed cycle of length at least two contains exactly one negative interaction,
2. the pattern admits an integer-coefficient realization with a positive equilibrium and an asymptotically stable four-edge boundary cycle attracting a nonempty open set of strictly positive initial states, and
3. every signed subgraph on at most $k$ vertices is qualitatively permanent. In fact, for every realization of such a subgraph with a positive equilibrium, every positive trajectory converges to that equilibrium.

Here $\dot x_i=x_i(r_i+\sum_j a_{ij}x_j)$, and an arrow $j\to i$ has sign $\operatorname{sgn}a_{ij}$. Self-interactions are strictly negative throughout and are left implicit in the interaction graph. A signed subgraph can omit vertices and any subset of off-diagonal arrows, retaining the signs of the remaining arrows. A pattern is qualitatively permanent if, for **every** compatible coefficient matrix and growth vector admitting a positive equilibrium, all positive trajectories exist globally and eventually stay in a common compact subset of the positive orthant for that realization.

Consequently, on the class satisfying the cycle condition, no list of forbidden signed subgraphs of uniformly bounded order characterizes qualitative permanence across dimensions. In particular, a finite list cannot do so. This conclusion concerns ordinary signed embeddings. Suppressing a relay or allowing an edge to map to a path changes the containment relation.

Lean verifies all three assertions and the forbidden-list conclusion, including the restriction to strongly connected input patterns. Section 3 gives the attractor argument. The small-subgraph theorem in Lean assumes fewer than $m+3$ vertices, which suffices for the stated cutoff. The proof in §2 also covers deleting a loop arrow without deleting a vertex. Section 5 gives an independent proof that the least population tends to zero on an open set. [Common permanence formulation](../../Maths/LotkaVolterraObstructions/PermanenceContract.lean) · [Main theorems](../../Maths/LotkaVolterraObstructions/Theorem.lean) · [Strongly connected case](../../Maths/LotkaVolterraObstructions/StrongHosts.lean) · [Attractor theorem](../../Maths/LotkaVolterraObstructions/CycleAttractor.lean)

## 1. The family

Take five core species $x_1,\ldots,x_5$ and $m\ge0$ new species $z_1,\ldots,z_m$. Put $z_0=12x_2$ as an abbreviation, including when $m=0$. The per-capita growth rates are
$$
\begin{aligned}
 f_1&=1-x_1+x_2+2x_3, & f_2&=3-2x_1-2x_2+12x_4,\\
 f_3&=3-x_1-x_3,      & f_4&=1-x_4-24x_5,\\
 f_5&=-(m+2)+z_m-x_5, & g_j&=1+z_{j-1}-z_j\quad(1\le j\le m).
\end{aligned}
$$
The equations are $\dot x_i=x_i f_i$ and $\dot z_j=z_j g_j$. All coefficients are integers and each relay has self-interaction $-1$. The cases $m=0,1$ recover the five-species seed and the six-species witness, respectively. The feedback loop runs from 2 through the relay chain to 5, then to 4 and back to 2. Its length is $m+3$ and its only negative edge is $5\to4$. The other simple cycles are the reciprocal pairs $1\leftrightarrow2$ and $1\leftrightarrow3$, each with opposite signs. Indeed, the loop meets the reciprocal pairs only at 2, and the two pairs meet only at 1. A simple cycle cannot traverse two of these pieces. Their union is strongly connected.

At an equilibrium with all relays present, $z_j=j+12x_2$. The five core equilibrium equations and all five core per-capita rates at such a lift are those of the seed. The positive core equilibrium is
$$
 x^*=(24797,1759,6331,1832,356)/10376 .
$$
Substitution, followed by $z_j^*=j+12x_2^*$, gives a positive equilibrium at every length. The identity valid **along trajectories**, including away from relay equilibria, is
$$
 f_5+\sum_{j=1}^m g_j=-2+12x_2-x_5. \tag{1}
$$
The constant $m$ and all relay coordinates cancel. These equations and the proof of the difficult connection below extend the exact six-species calculation. [Five-species source](https://arxiv.org/html/2610.38374v3) · [Six-species proof, §§1–6](../counterexample/PROOF.md)

## 2. Breaking the long loop gives diagonal stability

**Lemma.** Let $H$ be any signed subgraph of this family missing at least one vertex or arrow of the long loop. For every compatible interaction matrix $B$ there is a positive diagonal matrix $D$ with $DB+B^\top D$ negative definite.

Every arrow internal to a strongly connected component with at least two vertices lies on a simple directed cycle. Once the long loop is broken, the only possible such cycles are the two reciprocal pairs on the core. Within each nontrivial component the underlying undirected graph is a tree, with opposite signs on each pair. Choose one weight $d_i>0$ at a root. Recursively choose the weight at its neighbour $j$ to satisfy $d_i b_{ij}+d_j b_{ji}=0$. Opposite signs give a positive choice, and the tree gives a unique path to each new vertex. The symmetrized block is then diagonal with strictly negative entries. A singleton block has the same property.

Order the components from sources to sinks. To append one block, write the enlarged interaction matrix as $\left(\begin{smallmatrix}B_0&0\\C&B_1\end{smallmatrix}\right)$. If $P=-(D_0B_0+B_0^\top D_0)>0$ and $Q=-(D_1B_1+B_1^\top D_1)>0$, use $D=\mathrm{diag}(D_0,tD_1)$. The Schur complement of $P$ in the negative symmetrization is
$$
 tQ-t^2D_1CP^{-1}C^\top D_1 .
$$
It is positive definite for sufficiently small $t>0$. Induction proves the lemma for arbitrary component couplings.

For a positive equilibrium $a$ of $s+By$, use
$$
 V(y)=\sum_i d_i\bigl(y_i-a_i-a_i\log(y_i/a_i)\bigr).
$$
Its sublevels are compact in the open orthant and $\dot V=(y-a)^\top DB(y-a)\le-c\|y-a\|^2$ for some $c>0$. This gives forward existence and convergence to $a$ by LaSalle's invariance principle. Eventually every coordinate lies between half the smallest and twice the largest coordinate of $a$, independently of the initial point. This proves the universal permanence assertion for every broken-loop pattern.

We also need the face version. If $a$ is feasible on part of a face, use the term $d_i y_i$ at zero target coordinates. The derivative gains the term $\sum_{a_i=0}d_i y_i(s+Ba)_i$, which is nonpositive if all the missing rates in the face are nonpositive. The sublevel then bounds all coordinates above and the target residents away from zero. Finite-time positivity follows from the coordinate growth equations. The square distance is integrable by the derivative bound and uniformly continuous by boundedness of the field on the resulting box. Hence $y\to a$ from the face interior. This argument also shows that every internally feasible equilibrium on a broken-loop resident block is a hyperbolic sink in its resident coordinates. Indeed, for its Jacobian $\mathrm{diag}(a)B$, the diagonal Lyapunov weight is $D\,\mathrm{diag}(a)^{-1}$.

## 3. Four saddles and four connections for every length

All four boundary equilibria have every relay present. The table gives the five core coordinates and all absent-species rates, in the visiting order. Set $z_j=j+12x_2$ in each row.

| Node | Core coordinates $x_1,\ldots,x_5$ | Absent rates |
|---|---|---|
| $A$ | $(7/3,0,2/3,0,0)$ | $f_2=-5/3,\ f_4=1,\ f_5=-2$ |
| $B$ | $(7/3,0,2/3,1,0)$ | $f_2=31/3,\ f_5=-2$ |
| $C$ | $(17/4,13/4,0,1,0)$ | $f_3=-5/4,\ f_5=37$ |
| $E$ | $(5/4,1/4,0,0,1)$ | $f_3=7/4,\ f_4=-23$ |

Each resident support breaks the long loop, so its resident block is Hurwitz after scaling by the equilibrium coordinates, by §2. The full Jacobian is block triangular with the absent rates as its other eigenvalues. Each node is hyperbolic with a single positive eigenvalue.

For three of the connections, the union of the endpoint supports already breaks the long loop. Include all relays in each face below. Apply the face version of §2 with the indicated target.

| Connection | Core species in the face | Missing rates at target within this face |
|---|---|---|
| $A\to B$ | $1,3,4$ | All face species resident |
| $B\to C$ | $1,2,3,4$ | $f_3=-5/4$ |
| $E\to A$ | $1,2,3,5$ | $f_2=-5/3,\ f_5=-2$ |

It remains to prove $C\to E$ on the face $x_3=0$. Take a point in its relative interior. Logistic comparison bounds, in order, $x_4,x_2,z_1,\ldots,z_m,x_5,x_1$ above for all forward time. The upper per-capita bound for each coordinate is a constant minus a positive multiple of that coordinate, using the preceding bounds. For $m=0$ the input to $x_5$ is the already bounded $12x_2$. Also $f_1\ge1-x_1$, so $x_1\ge\min(x_1(0),1)>0$. These comparisons and finite-time positivity give a global solution.

Set
$$
 H=\frac{x_1^{144}x_4}{x_2^{72}x_5^{24}\prod_{j=1}^{m} z_j^{24}} .
$$
Equation (1) gives
$$
 (\log H)'=144f_1-72f_2+f_4-24\left(f_5+\sum_j g_j\right)
           =-23-865x_4. \tag{2}
$$
The previously obtained bounds give $0<x_4(t)\le C_0 e^{-23t}$ with a finite initial-state-dependent constant. In particular $x_4$ is integrable.

Remove species 4 as well as species 3 and denote the remaining vector by $y$. Its interaction block breaks the long loop, and its strictly positive equilibrium $a$ is the restriction of $E$. Use its entropy $V(y)$ from §2 along the actual forced solution. The only additional input is $12x_4$ in row 2. Thus
$$
 \dot V\le-c\|y-a\|^2+12d_2(y_2-a_2)x_4
          \le-c\|y-a\|^2+C_1x_4 .
$$
Since $V\ge0$ and $x_4$ is integrable, the squared distance has finite integral. Boundedness of the full trajectory makes this distance uniformly continuous, so it tends to zero. Together with the decay of $x_4$, this proves convergence to $E$ on the fourth face.

At each source, restrict the vector field to the union face. The unique positive eigenvalue is the rate of the entering species, and an unstable eigenvector has nonzero entering coordinate because the resident block is Hurwitz. The positive branch of the unstable manifold is therefore in the relative interior of that face. The source residents are initially positive and remain so at finite times. Face invariance and the four convergence results give actual orbits with the displayed endpoints.

The full equations define a forward semiflow on the closed orthant. The bounds $f_3\le3-x_3$ and $f_4\le1-x_4$ give upper bounds first for species 3 and 4. Bound species 2, the relay chain, species 5, and finally species 1 by the same scalar comparisons as on the fourth face, retaining the bounded term $2x_3$ in the last comparison. Coordinate hyperplanes are invariant, and a positive coordinate cannot reach zero in finite time. Thus boundedness gives continuation for every nonnegative initial state.

After deleting the identically zero columns of species 1 and the relays, the characteristic matrix, with columns ordered $4,2,5,3$, is
$$
 M=\begin{pmatrix}
 1&-5/3&-2&0\\
 0&31/3&-2&0\\
 0&0&37&-5/4\\
 -23&0&0&7/4
 \end{pmatrix}.
$$
Each row and each remaining column has exactly one positive entry. The cycle is simple, hyperbolic, and internally stable. Proposition 2.3 of Beldiman–Halanay gives asymptotic stability within the boundary. For $q=(200,17,88,2620)^\top$,
$$
 Mq=(-13/3,-1/3,-19,-15)^\top<0.
$$
Taking $p=-q$, and assigning any negative weight to deleted zero columns, gives the hypothesis of Hofbauer's full-orthant attraction theorem. Consequently the compact boundary cycle attracts an open set containing strictly positive points. Along such trajectories the least population tends to zero. This proves failure of qualitative permanence for the exhibited realization for every $m$. [Boundary stability, Proposition 2.3 and full-orthant criterion, Theorem 2.2](https://arxiv.org/html/2610.38374v3#S2) · [Hofbauer, Theorem 1(b), p. 111](https://homepage.univie.ac.at/josef.hofbauer/94tatra1.pdf)

### The Lean proof of attraction

Write $\Gamma_m$ for the union of the four complete orbits and the four equilibria $A,B,C,E$. The limits at both ends of each orbit make this union compact. A complete nonnegative trajectory whose backward limit is one of the nodes either stays there or follows its outgoing connection up to a single fixed time translation. For uniqueness, compare two outgoing trajectories at the same log density of the invading species. In this time variable the resident equations contract in a weighted quadratic norm near the source. The two trajectories approach the same source in the past, so they agree after a time shift. [Cycle as an explicit set](../../Maths/LotkaVolterraObstructions/CyclePoints.lean) · [Resident estimates](../../Maths/LotkaVolterraObstructions/NodeWeights.lean) · [Branch uniqueness](../../Maths/LotkaVolterraObstructions/BranchUniqueness.lean) · [Classification of complete trajectories from each node](../../Maths/LotkaVolterraObstructions/OutgoingClassification.lean)

To prove attraction on a coordinate face, consider trajectories that start close to a node and eventually leave a small ball around it. Compactness of time-shifted trajectories gives a complete limiting orbit confined to the ball throughout its past. Its exit point lies on the unique outgoing edge. When the invading species is absent the node instead attracts locally on that face. Propagating these estimates around the four connections gives one neighborhood attracted uniformly on the coordinate boundary. [Node estimates](../../Maths/LotkaVolterraObstructions/NodeDynamics.lean) · [Exit identification](../../Maths/LotkaVolterraObstructions/NodeCapture.lean) · [Uniform boundary attraction](../../Maths/LotkaVolterraObstructions/BoundaryAttraction.lean)

The product $P=x_4^{200}x_2^{17}x_5^{88}x_3^{2620}$ contracts over a common time interval near $\Gamma_m$. Boundary attraction on $P=0$ and compactness then give a neighborhood attracted in the whole orthant at sampled times. Continuity of the semiflow on bounded time intervals extends attraction to all real forward times and gives Lyapunov stability. Intersecting the attracting neighborhood with the strictly positive orthant gives a nonempty open set $V_m$. For every $x\in V_m$, all coordinates stay positive and $\operatorname{dist}(\Phi_t(x),\Gamma_m)\to0$ as $t\to\infty$. [Product contraction](../../Maths/LotkaVolterraObstructions/Transverse.lean) · [Transfer to the orthant](../../Maths/LotkaVolterraObstructions/CycleTransfer.lean) · [Unconditional theorem for every relay length](../../Maths/LotkaVolterraObstructions/CycleAttractor.lean)

## 4. Why bounded-size obstructions cannot characterize the property

Given $k\ge1$, choose $m=\max(0,k-2)$. The long loop has $m+3>k$ distinct vertices, while the host has $m+5=\max(5,k+3)$. An injection of at most $k$ vertices cannot cover that loop. Every signed subgraph on those vertices therefore satisfies §2, including after deleting arbitrary additional arrows. The full host fails qualitative permanence by §3.

If a sound and complete list of forbidden patterns of order at most $k$ existed on the cycle-admissible class, one listed pattern would embed in this host. The embedded pattern is itself cycle-admissible and permanent by §2. Yet it contains itself, contradicting soundness. This proves the theorem without relying on the enumeration in dimension six. It does not require every single-edge deletion of every host to restore permanence.

For $m=2$ the [exact checker](verify.py) tests the seven-species host directly for signed embeddings of the [49 patterns](../six-species-classification/minimal-obstructions.tsv) and finds none. It then runs the [classifier](../six-species-classification/classify.py) on the seven six-vertex restrictions. Each inherits the cycle condition and avoids the same patterns. The [six-species theorem](../../Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean) therefore gives qualitative permanence for all seven restrictions despite the attracting boundary cycle of the full system. The theorem about arbitrary cutoffs above uses neither the classifier nor this six-species implication. The [Rattle review](../../verification/rattle/paper-3/review.md) separates the seven finite checks from the application of Paper 2’s sufficiency theorem.

The same impossibility holds if soundness and completeness are required only on **strongly connected** cycle-admissible inputs. A candidate forbidden pattern embedded in our bad host can be disconnected. Its undirected graph has a leaf ordering after the long loop is cut. Complete each edge to a reciprocal pair of opposite signs and connect the roots of the resulting forest to one new vertex. The completed bidirected tree contains the candidate pattern, is strongly connected, and has only opposite-sign two-cycles. The forest theorem gives qualitative permanence for every compatible realization with a positive equilibrium. The candidate therefore embeds in an admissible permanent strongly connected input, contradicting soundness on that restricted domain. [Lean proof of the completion and impossibility theorem](../../Maths/LotkaVolterraObstructions/StrongHosts.lean)

## 5. Direct proof of nonpermanence in Lean

A second proof of nonpermanence uses a trapping region and invariant measures. It directly establishes that the least population tends to zero on an open set of positive initial states, for every relay length.

Start with a compact forward-invariant box whose relative interior contains $A$. Its lower bounds keep $x_1$ and all relay populations positive. Write $R=x_2+x_3$ and $S=x_3+x_4+x_5$. Cut the box twice by polynomial inequalities $U_i\ge d_i D_i$ with $d_i>0$. The polynomials are

$$
\begin{aligned}
U_1&=x_2+x_1x_3,& D_1&=x_1^2,\\
U_2&=x_3^4 x_1^4+x_4 x_1^6 x_2+x_5(\textstyle\prod_j z_j)x_2^4,&
D_2&=x_1^6x_2.
\end{aligned}
$$

On the first box, $U_1=0$ forces $R=0$ and $D_1>0$. After the first cut, $U_2=0$ forces $S=0$ and $D_2>0$. Compactness lets us choose each cut small enough to keep $A$ in the relative interior and put its equality surface where the vector field points inward. For the first surface the two relative growth rates are $f_2-2f_1=1-4R+12x_4$ and $f_3-f_1=2-x_2-3x_3$. For the second they are
$$
4f_3-2f_1-f_2=7-8x_3-12x_4,\qquad
f_4=1-x_4-24x_5,\qquad
f_5+\sum_j g_j-6f_1+3f_2=1-12x_3+36x_4-x_5.
$$
All the required rates are strictly positive near the corresponding zero set. Differentiating the polynomial differences proves forward invariance even where some coordinates vanish. The resulting compact set $K$ satisfies $R,S>0$. [Polynomial derivatives](../../Maths/LotkaVolterraObstructions/RepellerAlgebra.lean) · [Selection of the cuts](../../Maths/LotkaVolterraObstructions/Barriers.lean) · [Protected region](../../Maths/LotkaVolterraObstructions/ProtectedRegion.lean)

Put $P=x_4^{200}x_2^{17}x_5^{88}x_3^{2620}$ and $Q=200f_4+17f_2+88f_5+2620f_3$. Then $P'=PQ$ throughout the nonnegative orthant. On $K\cap\{P=0\}$ split an invariant probability measure according to the set of positive coordinates. Each piece of positive mass gives a stationary probability after normalization. Integrating the resident growth rates using regularized logarithms shows that the mean of the populations on each piece is an equilibrium, since all per-capita rates are affine. The conditions $x_1,z_j,R,S>0$ leave exactly $A,B,C,E$ as possible boundary means. The values of $Q$ there are $-13/3,-1/3,-19,-15$. Consequently every stationary law on the protected boundary has $\int Q\le-1/3$. Compactness of occupation measures gives a single $T>0$ with $\int_0^T Q(x(t))\,dt<0$ for every starting point on that boundary. [Support calculation](../../Maths/LotkaVolterraObstructions/BoundarySupports.lean) · [Stationary means](../../Maths/LotkaVolterraObstructions/BoundaryMeasures.lean) · [Uniform time window](../../Maths/LotkaVolterraObstructions/BoundaryWindow.lean)

Continuity and compactness give $\delta>0$ and $q<1$ such that whenever $x\in K$ and $P(x)<\delta$, the time-$T$ map satisfies $P(x(T))\le qP(x)$. The strict sublevel in the interior of $K$ relative to the nonnegative orthant is an open neighborhood of $A$ and contains strictly positive points. Iteration makes $P$ tend to zero at multiples of $T$. Boundedness of $Q$ on $K$ controls the intervening times. If all populations were at least $\varepsilon>0$, their weighted product would be at least $\varepsilon^{2925}$. Thus the least population tends to zero in real time on this open set. This trapping argument supplies its own open set. On the basin obtained from cycle attraction the least density also tends to zero, since every point of the cycle has a zero coordinate and the least density is bounded above by the distance to the cycle. The two arguments need not select the same open set. Combining the first conclusion with the all-coefficients subgraph theorem in §2 proves §4. [Continuous-time trapping proof](../../Maths/LotkaVolterraObstructions/Trapping.lean) · [Final theorems](../../Maths/LotkaVolterraObstructions/Theorem.lean)

## Attribution and verification

Hofbauer, Kon and Saito established the necessary cycle restrictions for qualitative permanence with strictly negative diagonal and proved sufficiency in dimensions at most three. Beldiman and Halanay gave the five-species seed and its attracting four-edge cycle. They also obtained examples in every dimension at least five by adjoining noninteracting species. Those examples retain the original five-species obstruction. In the open questions of their November 2026 revision they asked whether every larger failure contains one of their four motifs and explicitly proposed studying longer loops. [Hofbauer–Kon–Saito (2008)](https://doi.org/10.1007/s00285-008-0192-0) · [Beldiman–Halanay, Theorem 1.2, Corollary 1.3 and §6](https://arxiv.org/html/2610.38374v3)

The cycle restrictions matter for this comparison. An arbitrarily long directed cycle of positive interactions already violates the 2008 necessary condition. Deleting a vertex of that cycle leaves feed-forward paths, which are diagonally stable with negative self-interactions. The theorem here constructs counterexamples that pass the necessary cycle test at every length. [Necessary condition](https://homepage.univie.ac.at/josef.hofbauer/08jmb.pdf) · [Diagonal stability for forests](../../Maths/LotkaVolterraObstructions/BrokenOrder.lean)

The public six-species project already gave a fixed-speed one-relay counterexample avoiding all four five-species motifs, an exact logarithmic certificate, the transverse weights used here, and a six-species classification with 49 minimal obstructions. Its fast-species lemma gives a route to further subdivisions when the new species may be taken sufficiently fast at each step. The present family uses the same explicit relay equation at each insertion. The proof works for every length and pairs attraction with permanence for every small ordinary signed subgraph. [Six-species witness](../counterexample/) · [Fast-species lemma](../six-species-classification/RELAYS.md)

Kevin Fathi’s [*Odd-Cycle Frustration in Competitive Networks: An Exact Topology Characterization*, v1, Theorem 6.2 (2026)](https://doi.org/10.5281/zenodo.22165858) replaces a one-way edge in a certified competitive system by a path through two fast logistic mediators. The present construction gives a mixed-sign system with an attracting boundary cycle at every length, with all relays at unit speed.

A targeted review on 8 December 2026 of the original conjecture, the counterexample and its stated open questions, the public six-species work, and searches for later sign-pattern classifications found no independent statement of the following result. For **every** size cutoff there is a strongly connected, cycle-admissible counterexample all of whose signed subgraphs below or at the cutoff are qualitatively permanent. We also found no prior all-length proof of attraction for this explicit unit-speed relay family. These are the two contributions for which we claim apparent novelty. The searches cover publicly discoverable work and cannot establish absolute priority. [Verification instructions](README.md)
