# Synchronized species and signed quotient matrices

A six-species Lotka–Volterra system can fail permanence on a lower-dimensional invariant set containing strictly positive states. This gives a second use for five-species counterexamples, in addition to signed subgraph containment.

## Exact coordinate replication

Partition the species into nonempty blocks \(C_1,\ldots,C_m\), with \(\pi(i)=a\) for \(i\in C_a\). Prescribe positive constants \(c_i\). To realize an \(m\)-species interaction matrix \(B\) and growth vector \(s\), impose
\[
 r_i=s_{\pi(i)},\qquad \sum_{j\in C_b}A_{ij}c_j=B_{\pi(i)b}
 \quad\text{for all }i,b .
\]
Substitution of \(x_i=c_i y_{\pi(i)}\) into every per-capita equation gives \(r_i+(Ax)_i=s_{\pi(i)}+(By)_{\pi(i)}\). In particular every forward quotient solution produces a true forward solution in the full orthant. A strictly positive quotient equilibrium lifts to a strictly positive full equilibrium. For \(c_i=1\), a uniform permanence bound in the full system would be exactly the same bound on every positive quotient solution, since every quotient coordinate has at least one copy. A nonpermanent quotient realization therefore disproves qualitative permanence of the full sign pattern. The \(c_i\) give arbitrary positive coordinate scalings, which preserve all prescribed signs. If two proposed per-capita rows agree only up to a positive constant, divide that entire row and its intrinsic rate by that constant when choosing the realization; the equations above then hold exactly. [Lean proof in arbitrary finite dimension](../../Maths/SixSpeciesClassification/Clone.lean)

Coordinate synchronization and quotient dynamics have an established history in coupled-cell systems. Here the coefficients of a **particular** sign realization are free, and we use that freedom to obtain a nonpermanence witness. [Stewart, Golubitsky and Pivato, 2003](https://epubs.siam.org/doi/10.1137/S1111111103419896) · [Golubitsky, Stewart and Török, 2005](https://epubs.siam.org/doi/10.1137/040612634)

## All compatible signs

Fix a recipient \(i\) and a source block \(C_b\). If all entries of the corresponding row segment are zero, its sum has sign zero. If its nonzero entries all have one sign, only that strict sign is possible. If both signs occur, any real sum is possible. For each desired quotient entry \(B_{ab}\), intersect these sign sets over all \(i\in C_a\). These intersections characterize exactly the possible signed quotient matrices, entry by entry, including possible zero entries. The blocks of coefficients used for different constraints are disjoint.

For example, to construct any prescribed rational sum \(v\) in a mixed segment, give the positive entries total \(\max(v,0)+1\) and the negative entries total magnitude \(\max(-v,0)+1\). Divide each total equally over its prescribed positions. In a one-sign segment divide \(v\) over its nonzero entries. This construction first gives the products \(A_{ij}c_j\); divide by \(c_j>0\) for any specified concentration ratios. Each diagonal block can realize a strictly negative quotient diagonal whenever the original self-interactions are strictly negative, by choosing their magnitudes suitably. [Exact sign domains and constructive rational realization](clone_quotient.py)

Every cycle in an admissible host quotient with a negative diagonal has exactly one negative edge. To see this, consider a simple quotient cycle. For each of its edges and each actual recipient in the target block, some source in the predecessor block must contribute the sign of the edge. Follow those predecessors backwards, repeating the quotient cycle. Finite cardinality supplies a simple closed host walk between first repeated vertices. It goes round the quotient cycle an integer number of times, always with its specified edge signs. A quotient cycle with zero or with at least two negative edges would give a forbidden host cycle. Thus quotients with at most four blocks cannot supply a nonpermanence witness in this problem. For a nontrivial quotient of six vertices the remaining possibility is five blocks, exactly one of them a pair.

For that pair, incoming signs from each outside singleton must agree in both rows, including zeros. Outgoing signs toward an outside recipient follow the sum rule. Whenever an allowed five-species quotient contains a published obstruction, choose its nonpermanent realization and apply the construction. The exact synchronization test uses the actual host signs. An extra input to only one twin can destroy equality of the two abundance trajectories. The extension proof gives a perturbed realization whose positive trajectory still approaches the boundary. [Five-species obstruction theorem, Beldiman and Halanay, Proposition 6.1](https://arxiv.org/html/2610.38374v3#S6) · [Extension to all signed superpatterns](CLONE-EXTENSIONS.md)

## The nine-interaction example

With recipient rows the host is `-000-0/0-000-/00-00+/000--0/000+-+/++-00-`. Species 1 and 4 receive their sole external input from species 5, with the same negative sign. Requiring \(x_1=x_4\) gives the five-species pattern `-00-0/0-00-/00-0+/+00-+/++-0-`, using the block order \((\{1,4\},\{2\},\{3\},\{5\},\{6\})\). This quotient is exactly \(M_4\). In the published order, the full-to-quotient coordinate map is \((4,5,1,4,2,3)\).

The audit uses the published rational \(M_4\) entries and growth rates, rechecks the five union-face connections, the strict characteristic inequalities and the positive interior equilibrium, and constructs the explicit nine-interaction host with identical dynamics on the synchronous set. It also checks the lifted equilibria and every invasion rate at them. This proof establishes a failing positive trajectory in the six-species system. The quotient's boundary cycle attracts inside the synchronous subspace. The argument does not require attraction transverse to that subspace. [Published coefficients and certificate, Zenodo v1.4.0](https://zenodo.org/records/23744054) · [Independent exact replay](check_clone.py)

Lean checks all 30 block equations, the full sign pattern and both positive equilibria in `Clone.M4.realization`. The theorem `Clone.M4.permanent_descends` then proves that permanence of this exact six-species real-coefficient system implies permanence of the published five-species realization. The premise used to deduce nonpermanence comes from the five-species cycle argument. [Lean statements and proofs](../../Maths/SixSpeciesClassification/Clone.lean)

Run `python check_clone.py --show` in this directory to print the complete six-species rational matrix, growth vector, projection and positive equilibrium.

## Limits of affine lifts of a five-species counterexample

A possible extension of coordinate replication is to add a species with abundance \(x=b+\sum_i c_i y_i\) on an invariant hyperplane. Suppose the reduced equations on that hyperplane have intrinsic rates \(s_i\), matrix \(B\), and a strictly positive equilibrium \(y^*\) at which \(x>0\). The per-capita rate of the added species on this hyperplane is affine, say \(a+\sum_i \ell_i y_i\). Tangency requires the polynomial identity
\[
\sum_i c_i y_i\Big(s_i+\sum_j B_{ij}y_j\Big)
=\Big(b+\sum_i c_i y_i\Big)\Big(a+\sum_j\ell_j y_j\Big).
\]
It suffices that this identity hold on an open subset of reduced states. Polynomial equality then extends it to the coordinate axes. When the intercept is zero this is a linear Darboux polynomial. Its general coefficient conditions are known. The equilibrium test below applies those conditions to an attempted lift of a counterexample. [Linear Darboux polynomials, Lemma 2](https://doi.org/10.1007/s10884-025-10446-2)

**Nonzero intercept.** Assume the reduced matrix has strictly negative diagonal. If \(b\ne0\), the constant coefficient gives \(a=0\). The linear coefficient at \(i\) gives \(b\ell_i=c_i s_i\), so \(\ell_i=0\) when \(c_i=0\). The square coefficient gives \(c_i B_{ii}=c_i\ell_i\), so \(\ell_i=B_{ii}<0\) when \(c_i\ne0\). For any nonconstant lift the added species consequently has strictly negative per-capita growth at \(y^*\), contradicting equilibrium. This excludes all nonconstant affine lifts with nonzero intercept, in any dimension and for either sign of each \(c_i\).

**Two nonzero weights and zero intercept.** The following argument allows arbitrary reduced diagonal entries. Write the added abundance as \(c y_i+d y_j\), with \(c d\ne0\). Matching linear and mixed coefficients makes the two resident intrinsic rates equal and their coefficients equal on every column outside \(\{i,j\}\). Write \(u=B_{ii}-B_{ji}\), \(v=B_{ij}-B_{jj}\). The mixed coefficient gives \(du=cv\). Equality of both resident growth rates at equilibrium gives \(u y_i^*+v y_j^*=0\). Hence \(u(c y_i^*+d y_j^*)=0\). Positivity of the added species gives \(u=v=0\), so the two reduced rows coincide. A consistent reduced equilibrium equation then has a nontrivial kernel. Small changes along it lift to distinct strictly positive equilibria, which is impossible when the full interaction matrix is nonsingular. This includes every admissible full matrix in the census.

These exclusions narrow the invariant-hyperplane search. Ordinary copying uses one nonzero weight and zero intercept. Lean proves the nonzero-intercept contradiction from the tangency identity on the orthant by evaluation at zero and two points on each axis. For the two-coordinate case it verifies the implication from the mixed coefficient and equilibrium identities to equality of the row differences. [Lean proof](../../Maths/SixSpeciesClassification/AffineLift.lean)

### Applying the sign conditions to every remaining matrix

For the remaining six-species matrices, an invariant homogeneous hyperplane meeting the strictly positive orthant can involve **at most two** of the six abundances. To see the graph restriction, let \(P=\sum_{i\in J}\alpha_i x_i\) define a hyperplane meeting the positive orthant. Its nonzero coefficients have both signs. If the hyperplane is invariant, its tangency polynomial is divisible by \(P\), so \(\dot P=P(a+\ell\cdot x)\). For each \(j\notin J\), the coefficients of \(x_i x_j\) force \(A_{ij}=\ell_j\) for every \(i\in J\). For \(i\in J\), the square coefficient gives \(\ell_i=A_{ii}<0\). For distinct \(i,j\in J\) with \(\alpha_i,\alpha_j\) of the same sign, the mixed coefficient then gives
\[
|\alpha_i|A_{ij}+|\alpha_j|A_{ji}
=|\alpha_i|A_{jj}+|\alpha_j|A_{ii}<0.
\]
Thus at least one of the two interactions within every same-sign pair must be negative.

The verifier enumerates every subset \(J\) of size four, five, or six and every bipartition into coefficient signs, identifying a simultaneous sign reversal. For every currently unresolved matrix, each choice violates either the common external-column condition or the negative-pair condition. With three terms, eliminate the species whose coefficient sign occurs once. It becomes a homogeneous combination of two coordinates. The preceding two-coordinate argument excludes a positive equilibrium on that hyperplane because the full matrix is nonsingular. The only remaining homogeneous linear relations meeting the positive orthant are proportionalities between two species. The following argument shows why the positive equilibrium must lie in each such hyperplane. Nonlinear invariant sets require a separate analysis. [Exhaustive sign check](check_affine_lifts.py) · [Residual matrices](unresolved-6.tsv)


### Why the hyperplane contains the positive equilibrium

Plank studied how invariant hyperplanes affect Lotka–Volterra limit sets. Here the sign of the interaction across the two coefficient groups gives an explicit contraction estimate. [Plank (1999)](https://doi.org/10.1137/S0036139997319463)

For a homogeneous defining polynomial \(P=U-V\), let \(U=\sum_{\alpha_i>0}\alpha_i x_i\) and \(V=\sum_{\alpha_j<0}|\alpha_j|x_j\). The coefficient identities above give a skew array \(K_{ij}=\alpha_i(A_{ij}-\ell_j)\) on \(J\). For \(\alpha_i>0>\alpha_j\), a nonpositive \(K_{ij}\) would force \(A_{ij}\le A_{jj}<0\) and \(A_{ji}\le A_{ii}<0\). Admissibility forbids this reciprocal inhibition. Write \(E=\sum_{\alpha_i>0>\alpha_j}x_iK_{ij}x_j\). On the positive orthant \(E>0\). Skew-symmetry cancels the sums internal to each sign group, giving \(\dot U=hU+E\) and \(\dot V=hV+E\), with \(h=a+\ell\cdot x\). At a positive equilibrium \(h=-E/U<0\) and \(h(U-V)=0\), giving \(P=0\).

Along a positive orbit, \(P'=hP\) preserves the sign of \(P\). When \(U\ge V\), \((P/U)'=-(E/U)(P/U)\). The positive number \(\kappa=\min_{\alpha_i>0>\alpha_j}K_{ij}/(\alpha_i|\alpha_j|)\) satisfies \(E\ge\kappa UV\). Interchanging \(U,V\) in the other ordering therefore gives
\[
\frac{|U(t)-V(t)|}{\max(U(t),V(t))}
\le \frac{|U(0)-V(0)|}{\max(U(0),V(0))}
   \exp\!\left(-\kappa\int_0^t\min(U(s),V(s))\,ds\right).
\]
The relative difference tends to zero if the integral diverges, with exponential decay if both sums eventually have a positive lower bound.

Every bounded positive forward trajectory approaches the plane in absolute distance. Order the two sums as \(L\ge S>0\), which is valid for the entire trajectory since the sign of \(U-V\) is constant. The excess ratio \(Q=L/S-1\) obeys
\[
Q'=-E(L-S)/S^2\le-\kappa(L-S).
\]
Consequently \(\int_0^t |U-V|\,ds\le Q(0)/\kappa\) for every \(t\). On a bounded orbit, \((L-S)'=h(L-S)\) is bounded, so the gap is uniformly continuous and integrable on the half-line. If it attained any fixed positive height arbitrarily late, uniform continuity would supply disjoint intervals of a fixed length and positive area, contradicting integrability. The Euclidean distance to the plane is \(|U-V|/\|\alpha\|_2\), and therefore tends to zero. The coefficient of \(E\) and the estimates are uniform over states for fixed \(A,\alpha\).

Lean checks the coefficient identities, the equilibrium consequence, skew cancellation, the positive lower bound for the cross-group sum, the scalar relative-difference bound, and integrability and convergence of the absolute difference for bounded cofactor. [Absolute convergence proof](../../Maths/SixSpeciesClassification/DarbouxBounded.lean) · [Darboux coefficient and flux proofs](../../Maths/SixSpeciesClassification/DarbouxCut.lean) · [Scalar contraction proof](../../Maths/SixSpeciesClassification/AffineLift.lean)

### No invariant affine hyperplane with nonzero intercept on the 680 residual patterns

The 680 patterns in the following results are the frontier at revision `af26f80`. The affine checker reconstructs this cohort by including classes subsequently settled for every realization.


Write \(P=b+\sum_{i\in J}\alpha_i x_i\), where \(b\ne0\), \(J\ne\varnothing\), and each listed coefficient is nonzero. Invariance of the hyperplane implies that the quadratic polynomial \(\dot P\) vanishes there. Dividing by the affine linear polynomial \(P\) gives \(\dot P=P(a+\ell\cdot x)\). Tangency on a relatively open subset of the hyperplane already suffices. Comparing constant and linear coefficients gives \(a=0\) and \(b\ell_j=\alpha_j r_j\), with \(\alpha_j=0\) off \(J\). In particular \(\ell_j=0\) outside \(J\). For \(i\in J\) and \(j\notin J\), the coefficient of \(x_ix_j\) gives \(A_{ij}=\ell_j=0\). Thus no edge enters \(J\) from its complement. Every residual interaction graph is strongly connected, so \(J\) must contain all six species.

The square coefficients now give \(\ell_i=A_{ii}<0\). For every pair of coefficients with the same sign, the mixed coefficient comparison gives \(|\alpha_i|A_{ij}+|\alpha_j|A_{ji}=|\alpha_i|A_{jj}+|\alpha_j|A_{ii}<0\). At least one interaction in that pair must be negative. Every residual matrix contains three species for which all six directed cross-interactions are nonnegative. Two of their three coefficients must have the same sign, a contradiction. This excludes every such affine hyperplane for every realization, without any restriction on the intrinsic rates or any positive-equilibrium assumption.

The verifier finds a triple in each pattern and independently checks all 32 full-support sign assignments up to simultaneous reversal, including the all-positive assignment. All 21,760 assignments fail. The controls verify integer realizations of the logistic plane \(\sum x_i=1\) and a plane supported on a proper subset that receives no outside input. [Exhaustive sign check](check_affine_lifts.py)

**Multiplicative levels.** Suppose a realization has a positive equilibrium and the positive hypersurface \(\prod_i x_i^{w_i}=c\), \(c>0\), \(w\ne0\), is invariant. Logarithmic differentiation puts the level in \(w^\top(r+Ax)=0\), a genuine affine hyperplane because \(A\) is nonsingular. The level is smooth since the logarithmic gradient has entries \(w_i/x_i\). Its inclusion in a hyperplane of the same dimension makes it relatively open there. The polynomial vector field is tangent on that open set, hence on the entire hyperplane. The intercept exclusion makes this plane homogeneous, and the quotient argument below proves permanence for the positive trajectories it contains. Thus an invariant positive multiplicative level cannot carry a trajectory tending to the boundary on these 680 patterns.

### Permanence on each invariant homogeneous hyperplane

Fix a realization of one of the 680 sign patterns in this sample with a strictly positive equilibrium, and an invariant homogeneous hyperplane meeting the positive orthant. The preceding results give a pair of species with \(x_j=c x_i\), \(c>0\), and place the full positive equilibrium on that plane. On the plane the per-capita rates of these two species agree: differentiating \(x_j=c x_i\) and dividing by their positive abundances gives the equality. Substituting \(x_j=c x_i\) therefore gives a five-species Lotka–Volterra system with a positive equilibrium. Its column for the merged pair is the sum of the two original columns weighted by \(1,c\); equal per-capita rates give the same quotient row for either member of the pair.

The exact sign check tests all 10,200 pair partitions. Across the 680 representatives, 133 admit a compatible pair, with 140 compatible pairs in total. Each pair has exactly one possible quotient sign matrix even when all diagonal signs are allowed. These 140 matrices give 139 classes up to relabelling. Each has strictly negative diagonal, satisfies the cycle condition, and has a positive five-species certificate. For the fixed realization and plane, quotient permanence supplies common ultimate positive lower and upper bounds for all five coordinates. Multiplication by \(c\) supplies the corresponding bounds for the sixth coordinate. Every positive trajectory on this plane therefore eventually stays in the same compact subset of its positive part. The entry time may depend on the trajectory. [Exhaustive check and controls](check_affine_lifts.py) · [Five-species classification](PIVOT-CERTIFICATES.md)

### Permanence of the full realization when it has an invariant homogeneous hyperplane

**Theorem.** Fix coefficients of one of the 680 patterns in this sample. Suppose the system has a positive equilibrium and an invariant homogeneous hyperplane meeting the positive orthant. Every positive trajectory of this realization is permanent in the sense that the same compact subset of the positive orthant eventually contains it. For six of the 139 quotient classes every positive trajectory converges to the equilibrium. The hypothesis on the coefficients is essential to this argument.

Write the plane as \(x_j=c x_i\), let \(y\) be the five retained coordinates, and put \(e=x_j-c x_i\). For the quotient matrix \(B\), equilibrium \(z>0\), and the retained entries \(\beta\) of column \(j\) of the full matrix, the actual trajectory satisfies
\[
 (\log y)'=B(y-z)+\beta e(t).
\]
The full cycle condition gives compact absorption. The absolute-gap estimate above gives \(e(t)\to0\) and \(\int_0^\infty |e(t)|\,dt<\infty\). Its full omega-limit set therefore lies on the plane. Projection identifies this limit set with a compact invariant internally chain transitive set \(L\) of the quotient flow.

The quotient has a compact attractor \(A_+\) in its positive orthant, attracting every compact subset there, by quotient permanence and compact absorption. If \(L\) contains any positive point \(u\), then \(L\subset A_+\). Indeed, for each sufficiently small compact distance neighbourhood \(N\) of \(A_+\) inside the positive orthant, all sufficiently large times carry \(N\cup\{u\}\) a fixed positive distance inside \(N\). Internal chains from \(u\) with sufficiently long time steps and small jumps stay inside \(N\) after their first step. Shrinking \(N\) proves the assertion. Consequently a positive point in each orbit's limit set suffices: the lift of \(A_+\) has common positive coordinate bounds independent of the initial state. [Interior attractor theorem and face decomposition](WEAK-GRAPH.md)

**Strict-gain graph, 120 classes.** The exact certificates use 84 linear, 25 one-coordinate pivot, five two-coordinate pivot, four Schur-pivot and two flux queries, all in strict-gain mode. For each such realization the boundary of the quotient has an acyclic Morse decomposition. If \(L\) were contained in that boundary, internal chain transitivity would put it in one compact resident set of proper support \(S\). Resident logarithms along the original orbit would then be eventually bounded, and all quotient outsiders would tend to zero. Integrating the projected equation and using \(e(t)\to0\) gives resident mean density \(y^S\), by invertibility of \(B_{SS}\). Some missing species has strictly positive invasion rate at \(y^S\), since the full positive quotient equilibrium is the unique saturated equilibrium of the P-matrix problem. Its log abundance would grow linearly, contradicting compact absorption. [Strict-gain proof](WEAK-GRAPH.md) · [Exact graph certificates](PIVOT-CERTIFICATES.md)

**Successive invasion, 13 classes.** Fix a resident prefix \(U\) whose coordinates have positive lower limits along the orbit, starting with the empty prefix. When the next species \(k\) has strictly positive invasion at every feasible mean missing \(k\) and containing \(U\), every invariant probability on \(E=L\cap\{y_k=0\}\) has strictly positive mean per-capita growth for \(k\). This follows by ergodic decomposition and the affine mean equations; there are finitely many resident supports. If \(E\) is empty the required lower limit already holds. Otherwise compactness of occupation measures gives a fixed positive growth integral over some time \(T\), uniformly on \(E\). The same strict bound with a smaller margin holds for the full flow near the lift of \(E\) by finite-time continuous dependence. At all sufficiently late times with \(y_k\) sufficiently small, the orbit is in this neighbourhood since it approaches its omega limit. On a grid of step \(T\), small values therefore grow by a fixed factor greater than one. A bound on \(|(\log y_k)'|\) controls the decline from larger values and between grid times. This gives \(\liminf y_k>0\) and advances the prefix. [Average-growth estimate](POSITIVE.md)

The matching certificate supplies such a next species or a smaller Schur system with a strict invasion order. To see why the last case transfers, let \(R\) be the complement of \(U\), write \(s=-Bz\), and take an ergodic probability on \(L\) with mean \(v\). The prefix is always resident, so \(s_U+B_{UU}v_U+B_{UR}v_R=0\). Thus the actual mean growth on \(R\) is \(s_R-B_{RU}B_{UU}^{-1}s_U+Cv_R\), where \(C=B_{RR}-B_{RU}B_{UU}^{-1}B_{UR}\). Here \(-C\) is a P-matrix, \(z_R\) is a positive equilibrium of the reduced system, and \(v_R\) is a feasible reduced equilibrium on its resident support. Each strict reduced invasion step therefore supplies the preceding neighbourhood argument for the original orbit. For at most two remaining species the P-matrix pair argument gives the order. All 128 eligible three-species prefixes exclude a negative triangle, giving a strict first invader and then the pair argument. Across the 22 eligible four-species prefixes, the path sign enclosures yield 16 distinct signed reduced matrices. The checker replays the four-species strict sequential proof for each. These counts range over all possible prefixes of the 13 matrices. [Matching and triple argument](POSITIVE.md) · [Four-species sequential proof](FOUR_SPECIES.md)

**Diagonal Lyapunov stability, six classes.** These five-species blocks have no simple directed cycle of length at least three. Choose positive diagonal \(D\) with \(DB+B^\top D\) negative definite and set \(V(y)=\sum_k D_{kk}(y_k-z_k-z_k\log(y_k/z_k))\ge0\). Along the full orbit,
\[
 V'=(y-z)^\top DB(y-z)+(y-z)^\top D\beta e(t)
 \le -a\|y-z\|^2+b|e(t)|
\]
for some \(a>0\) and finite \(b\), by boundedness. Integration gives \(\int_0^\infty\|y-z\|^2dt<\infty\). Bounded derivatives give uniform continuity, hence \(y\to z\). Since \(e\to0\), the omitted species tends to \(c z_i\) as well. [Diagonal stability criterion](POSITIVE.md) · [Audit of all quotient proof types](check_affine_lifts.py)

### Fixed coordinates and proportional species on every invariant log-affine flat

Let \(A\) be a nonsingular \(n\)-species interaction matrix. Suppose the entire set
\[
 S=\{x\in\mathbb R^n_{>0}:W\log x=b\}
\]
is nonempty and forward invariant, where \(W\) has rank \(k>0\) and the logarithm is coordinatewise. Then some coordinates on \(S\) are fixed at positive constants and the rest form \(d=n-k\) proportionality blocks, one freely varying positive abundance per block. In particular every positive equilibrium belongs to \(S\). Log-affine compatibility manifolds also arise from stoichiometric conservation laws for generalized Lotka–Volterra systems. Here a single invariant level and nonsingularity of the ordinary interaction matrix suffice. [Rojas La Luz, Yu and Craciun, Lemma 4.1](https://epubs.siam.org/doi/10.1137/24M1719888)

**Proof.** Differentiating the defining equations along solutions puts \(S\) in \(H=\{x:W(r+Ax)=0\}\). Since \(WA\) has rank \(k\), this affine space has dimension \(d\). If \(d=0\), the unique point of \(S\) is an equilibrium. For \(d>0\), fix \(c\in S\) and choose an \(n\)-by-\(d\) matrix whose columns form a basis of \(\ker W\). Write its rows as \(m_i\). The entire set has the parametrization \(x_i=c_i\exp(m_i\cdot t)\), \(t\in\mathbb R^d\). Group equal nonzero rows, calling their distinct values \(v_1,\ldots,v_s\). The parametrization is a constant vector plus \(\sum_{a=1}^s u_a\exp(v_a\cdot t)\), where the nonzero \(u_a\) have disjoint supports.

The functions \(1,\exp(v_1\cdot t),\ldots,\exp(v_s\cdot t)\) are linearly independent. Choose a line direction for which the \(s+1\) exponents, including zero, have distinct projections. Derivatives along the line of orders zero through \(s\) give an invertible Vandermonde matrix. Thus the exponential-coordinate vectors affinely span \(\mathbb R^s\), and independence of the \(u_a\) gives \(\dim\operatorname{aff}(S)=s\). The original rows span \(\mathbb R^d\), so \(d\le s\le\dim H=d\). The distinct nonzero rows are consequently a basis. Their exponential coordinates \(y_a=\exp(v_a\cdot t)\) range independently over all positive values. With \(C_0=\{i:m_i=0\}\) and \(C_a=\{i:m_i=v_a\}\), this gives \(x_i=c_i\) on \(C_0\) and \(x_i=c_i y_a\) on \(C_a\). The corresponding affine hull equals \(H\), and \(S=H\cap\mathbb R^n_{>0}\). A positive equilibrium solves \(r+Ax=0\), hence is in \(S\).

**Permanence on the flat.** For a variable block \(C_a\), invariance equates its members' per-capita rates at every \(y>0\). Matching affine coefficients gives a reduced Lotka–Volterra system with
\[
 s_a=r_i+\sum_{j\in C_0} A_{ij}c_j,\qquad
 B_{ab}=\sum_{j\in C_b} A_{ij}c_j \qquad(i\in C_a).
\]
Assume the host has negative diagonal and every directed simple cycle has exactly one negative edge. The positive edges inside any block form an acyclic graph. Choose a recipient in \(C_a\) with no positive incoming edge from its block. Its row sum gives \(B_{aa}\le A_{ii}c_i<0\). Each nonzero edge of a simple quotient cycle has, for every recipient, a contributing host edge of the same sign. Follow successive predecessors until a host vertex first repeats. The intervening simple host cycle makes a positive integer number of turns around the quotient cycle and has exactly one negative edge. The quotient cycle therefore also has exactly one. The positive host equilibrium supplies a positive reduced equilibrium.

Now take a realization of one of the 680 residual six-species patterns with a strictly positive equilibrium. The cycle signs give positive principal minors of \(-A\), hence nonsingularity. The reduced system is permanent in dimensions one through four by the low-dimensional theorem. In dimension five, \(S\) is the positive part of an affine hyperplane. Polynomial tangency extends from this relatively open part to its entire hyperplane, so the hyperplane result above applies. In dimension zero the positive solution is constant. In every case a compact absorbing subset for the positive dynamics on \(S\) is obtained by reinserting the fixed coordinates and scaling the variable ones by \(c_i\). Thus no positive trajectory on a proper invariant log-affine flat can have a boundary accumulation point. [Four-species theorem and component transfer](supplement/supplement.typ) · [Finite four-species verification](FOUR_SPECIES.md)

Lean checks the scalar Lyapunov implication used in the six diagonal cases, including convergence from uniform continuity and integrable scalar forcing. The relative-entropy derivative, matching transfers and ecological limit-set arguments are written proofs. [Lean Lyapunov proof](../../Maths/SixSpeciesClassification/DarbouxLyapunov.lean)

### The support of a mixed-sign invariant hyperplane has even size

Suppose the full interaction matrix \(A\) is nonsingular and the system has a positive equilibrium \(z\). Retain the negative-diagonal and reciprocal-pair assumptions above. For any invariant homogeneous hyperplane meeting the positive orthant, let \(J\) be the support of its defining form. The skew matrix \(K_{ij}=\alpha_i(A_{ij}-\ell_j)\) on \(J\) is invertible. In particular, \(|J|\) is even, in any number of species.

Indeed, the common intrinsic rate on \(J\), the common entries \(A_{ij}=\ell_j\) in columns outside \(J\), and the equilibrium equations give \(Kz_J=-h(z)\alpha_J\). The cut argument gives \(h(z)<0\). If \(Kv=0\), skew-symmetry gives \(v^\top K=0\), so multiplying the equilibrium identity by \(v^\top\) gives \(v^\top\alpha_J=0\). Set \(w_i=\alpha_i v_i\) on \(J\) and \(w_i=0\) elsewhere. For \(j\in J\), \((w^\top A)_j=(v^\top\alpha_J)\ell_j+(v^\top K)_j=0\). For \(j\notin J\) just the first term occurs, again giving zero. Full nonsingularity forces \(w=0\), and each \(\alpha_i\) on \(J\) is nonzero, so \(v=0\). Thus \(\det K\ne0\). Finally \(\det K=\det K^\top=\det(-K)=(-1)^{|J|}\det K\), proving the parity claim.

Lean derives the skew equilibrium identity from the original resident equations and verifies both invertibility and even support. [Lean proof](../../Maths/SixSpeciesClassification/DarbouxParity.lean)
