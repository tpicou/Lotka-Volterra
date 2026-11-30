# Repulsion on a ring of supports missing two species

Consider $\dot x_i=x_i(r_i-(Mx)_i)$ with positive equilibrium $z=M^{-1}r$. Assume that all principal minors of $M$ are positive. At a boundary support $S$ the resident mean solves $M_{SS}x_S=r_S$. Write $T=S^c$ and $\lambda_T=r_T-M_{TS}x_S$ for its missing-species invasion rates. Since $z-x=M^{-1}(r-Mx)$ and $r-Mx$ vanishes on $S$,
\[
z_T=C_{TT}\lambda_T,\qquad C=M^{-1}.
\]
This argument also applies to a resident invariant probability satisfying the same mean equations.

## Local inequality

Let $T=\{i,j\}$, ordered so that the growth rates are $(-\ell,g)$ with $\ell\ge0$ and $g>0$. Write $C_{TT}=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$. Jacobi’s complementary-minor formula gives $a,d,ad-bc>0$. With $x=z_i$, $y=z_j$, $u=\sqrt{ad}$ and $v=\sqrt{ad-bc}$, one has $x=bg-a\ell$ and $y=dg-c\ell$. Expansion gives
\[
a\left[b^2g y-\ell x(u+v)^2\right]=(bu g-a(u+v)\ell)^2.
\]
Hence $b>0$ and $\ell x(u+v)^2\le b^2 g y$. The estimate includes $\ell=0$. The constant is sharp even on positive full means. For $a=d=1$, $b=1/2$, $c=0$, $g=1$ and $\ell=1/4$, equality holds at $(x,y)=(1/4,1)$.

## Circuit criterion

Suppose that distinct missing species form a directed cycle $i_1,\ldots,i_k,i_1$, $k\ge3$. Support $S_t$ misses exactly $i_t,i_{t+1}$. Its rates at those species are $-\ell_t,g_t$. Put $D=\det M$, $G=\operatorname{adj}M$, $D_S=\det M_{SS}$ and read subscripts modulo $k$. The circuit repels all occupation mixtures whenever
\[
\prod_t G_{i_t i_{t+1}}
<
\prod_t\left(\sqrt{G_{i_t i_t}G_{i_{t+1}i_{t+1}}}
             +\sqrt{D D_{S_t}}\right). \tag{1}
\]
Indeed $C=G/D$ and $G_{ii}G_{jj}-G_{ij}G_{ji}=D D_S$ for $S=\{i,j\}^c$. Multiply the local inequalities over all supports. The factor $\prod_t z_{i_t}$ cancels, and (1) gives $\prod_t\ell_t<\prod_t g_t$.

For an occupation mixture with positive mass $m_t$ at every support, nonpositive mean growth in each species would imply $m_tg_t\le m_{t+1}\ell_{t+1}$ for every $t$. Multiplication contradicts the strict product inequality. If some masses vanish, choose a positive mass followed by a zero mass on the ring. Its gain species has strictly positive mean growth. A recurrent component containing additional supports requires its own mixture argument.

The same comparison applies to a collection of supports missing at most two species. A support missing one species has positive rate there by the one-dimensional formula. At a two-species support at least one missing rate is positive. Indeed the principal inverse block is a $P$-matrix, so a nonzero vector of componentwise nonpositive rates cannot map to a strictly positive vector. For each support with a negative rate, seek species weights $p_j/p_i>\ell/g$. Taking logarithms gives strict difference inequalities. If every directed cycle has $\prod\ell/g<1$, add a common sufficiently small positive number to each log edge length. Every cycle still has negative total length. Maximum path lengths from a new zero-distance source are finite, and their exponentials give the required $p$. A zero loss needs only $p_j>0$. The weighted growth is strictly positive at every such support.

## When the rate pairs can contract

There is an exact converse to the coefficient inequality for the missing-rate equations considered by themselves. Fix $M$, a ring of distinct species and its two-missing supports. Suppose all crossing entries $b_t=C_{i_t i_{t+1}}$ are positive. At edge $t$ use the notation $a_t,d_t,u_t,v_t$ of the local inequality and put
\[
K=\prod_t\frac{b_t}{u_t+v_t}.
\]
If $K<1$, every simultaneous choice of positive full means producing the prescribed rate signs gives $\prod_t\ell_t<\prod_tg_t$. If $K=1$, strict contraction is impossible and equality is attainable. If $K>1$, some choice of positive full means gives strictly negative loss rates, strictly positive gain rates, and $\prod_t\ell_t>\prod_tg_t$.

To prove the attainability statements, suppress the edge index and write $t=x/y$ and $R=\ell/g$. The equality ratios in the square identity are
\[
t_*=\frac{b}{d}\frac{u}{u+v},
\qquad
R_*=\frac{b}{a}\frac{u}{u+v}.
\]
Since $\prod a=\prod d=\prod u$ around a ring, $\prod t_*=\prod R_*=K$. When $K\ge1$, choose $t=K^{-1/k}t_*$ at every edge. The ratios multiply to one, so positive means with $z_{i_s}/z_{i_{s+1}}=t_s$ exist. Assign arbitrary positive means to species outside the ring and take $r=Mz$.

The function $R(t)=(b-dt)/(a-ct)$ is positive and strictly decreasing for $0<t\le t_*$. Indeed $dt_*<b$, while $a-ct_*=av/u>0$. If $c\ge0$, $a-ct$ is no smaller than $a-ct_*$ on this interval, and if $c<0$ it exceeds $a$. Differentiation now gives $R'(t)=-(ad-bc)/(a-ct)^2<0$. Substitution yields $R(t_*)=R_*$. Also $d-cR(t)=(ad-bc)/(a-ct)>0$, so $g=z_j/(d-cR(t))>0$ and $\ell=R(t)g>0$ realize the missing-rate equations. For $K=1$ they realize equality. For $K>1$ each $R(t)>R_*$ and the product exceeds $K>1$. The upper bounds for $K\le1$ follow by multiplying the local inequality.

The conclusion for $K>1$ concerns the missing-species rates at the formal support equilibria. A boundary cycle in the ecological flow additionally requires positive means on all resident species, the appropriate resident dynamics and connecting orbits, and an attraction argument for positive initial conditions.

## Two polynomial tests

The normalized gains are positive, and principal determinant polynomials have a positive constant and nonnegative coefficients. Let $J=\prod_t G_{i_t i_{t+1}}$, $U=\prod_t G_{i_t i_t}$ and $B=\prod_t D D_{S_t}$. Each test below suffices for (1).

1. Let $E$ be the positive-coefficient part of the expanded polynomial $J-U$. If $B-E^2$ has nonnegative coefficients, then $J\le U+\sqrt B$. Expanding the right side of (1) yields both $U$ and $\sqrt B$ together with strictly positive mixed terms. One can also majorize each positive crossing cofactor by its positive-coefficient part before multiplication. If their product is coefficientwise bounded by $U$, the comparison follows directly.
2. If $\prod_t (G_{i_t i_t}G_{i_{t+1}i_{t+1}}+D D_{S_t})-J^2$ has nonnegative coefficients, drop the positive cross term from each squared factor on the right of (1). The resulting strict increase proves (1).

The verifier checks Jacobi’s complementary-minor identity by exact coefficient comparison on every edge of each ring. Its monomial packing reserves enough bits for products of $2n$ multilinear determinants.

## A three-node example

For pattern 762908420/60900400, the support masks $57,58,60$ form a candidate with loss-to-gain cycle $0\to2\to1\to0$, using zero-based indices. In the normalized $M=-A$, write $a=-M_{32},\, b=-M_{35},\, c=M_{41},\,d=-M_{50},\,e=M_{53},\,f=M_{54}$. The other nonzero entries have magnitude one. The crossing cofactors are
\[
G_{02}=ae(1+c),\qquad G_{21}=cf(1-b),\qquad G_{10}=d(1+a).
\]
The principal determinants contain the positive terms
\[
G_{00}>ae(1+c),\qquad G_{22}>cd,\qquad G_{11}>f(1+a).
\]
If $G_{21}\le0$, the corresponding loss-to-gain edge is impossible. Otherwise the displayed bounds give $G_{02}G_{21}G_{10}<G_{00}G_{22}G_{11}$. In fact the signs themselves are inconsistent. The equations $z_i=bg-a\ell$ and $z_j=dg-c\ell$ imply $z_i/z_j\le b/d$ since $ad-bc>0$. Multiplying these inequalities would require the opposite weak product comparison.

## Eliminating a species that gains at one support

The same square estimate applies to a convex combination of boundary equilibria. For a mixture with mean abundance $\bar x$ and mean growth $\bar\lambda$, affinity gives $z-\bar x=C\bar\lambda$. Suppose its only possible nonzero rates are $-\ell$ at $i$ and $g>0$ at $j$. If species $i$ is absent throughout the mixture, $z_i=bg-a\ell$ holds exactly, and $z_j-\bar x_j=dg-c\ell$. Since $\bar x_j\ge0$, the local bound with $y=z_j-\bar x_j$ implies the bound with $y=z_j$. Thus the losing species must stay absent in the mixed supports. The gaining species can have a positive mean density.

Here is a finite elimination which constructs such mixtures. Start with columns of invasion rates. Each column has a single strictly positive gainer, and every other nonzero entry is nonpositive. A column may itself represent a normalized mixture of feasible supports. Suppose only column $T$ gains in row $j$. For each other column $s$ put
\[
a_s=-\lambda_j(s)/\lambda_j(T)\ge0,\qquad
\widetilde\lambda(s)=\lambda(s)+a_s\lambda(T).
\]
The new column is a positive multiple of a convex mixture and its entry in row $j$ is zero. In a hypothetical componentwise nonpositive mixture with masses $m_s$ and $m_T$, the row-$j$ inequality gives $m_T\le\sum_s m_sa_s$. Replacing each other column by its new value and removing $T$ adds a nonnegative multiple of $\lambda(T)$ to the total. Every row other than $j$ stays nonpositive. Some remaining mass is positive, as column $T$ alone has a strictly positive entry. Dividing each new column by $1+a_s$ and rescaling its mass preserves this argument.

The search chooses a pivot only when this addition preserves the original positive gainer in every affected column. It tracks the possible nonpositive rates and the union of resident supports in each new mixture. A species without any possible loss forces the mass of all its gaining columns to zero. These operations stop successfully when no columns remain, or when each column has at most one loss and the losing species is absent throughout that column. In the latter case the cycle inequalities (1) give a positive weighting as above. Thus a successful reduction excludes every hypothetical nonpositive mixture on the initial supports with their stated rate signs.

For example, take pattern 7058b0210/200030210 and the candidate supports $27,30,49,53,60$. At support 49, species 2 gains while 1 and 3 can lose. At support 53, species 3 gains while 1 can lose. Add $-\lambda_3(49)/\lambda_3(53)$ times the second column to the first. Species 1 is absent in both supports, so the combined column qualifies for the local inequality with loss 1 and gain 2. The four resulting loss-to-gain edges form $0\to1\to2\to5\to0$ and pass (1).

The historical replay also tests all candidate orderings of a closure record’s entire support set in which each node has a single expanding outsider, the other outsiders have nonpositive growth, the connection stays on the boundary, and the endpoints satisfy the recorded signs. It deduplicates identical orderings per pattern. The 40 two-missing-species rings belong to this broader set.

| Nodes | Candidate itineraries | Certified by species elimination | Excluded by inconsistent signs |
| ---: | ---: | ---: | ---: |
| 3 | 11 | 11 | 0 |
| 4 | 49 | 44 | 5 |
| 5 | 65 | 58 | 7 |
| 6 | 32 | 28 | 4 |
| **Total** | **157** | **141** | **16** |

For the sixteen remaining candidates, the replay adds positivity of the resident means and the required single-expander signs. Principal-sign propagation excludes eight, ordinary growth elimination excludes one and anchored growth elimination excludes seven. The enumeration concerns a prescribed ordering of each entire closure record. Components combining several records, multiple expanding outsiders, and more general recurrence require further arguments. [Species elimination and enumeration](condensed_cycles.py)

## From a ring certificate to a class verdict

For each signed pattern in the whole-class manifest, the verifier rebuilds its closure records and propagates principal signs. It requires every surviving cycle to span all species. For a prescribed root record it collects overlapping compatible records into a possible strongly connected component. If a species has strictly positive growth whenever absent on some remaining supports and zero growth on the rest, those positive terms must have zero mass in any hypothetical nonpositive mixture. The verifier removes them and repeats.

The remaining support set can overestimate what is feasible for a fixed matrix. Before using a potential support as an auxiliary column with positive mass, the verifier checks positivity of its resident coordinates. Under the positive-principal-minor assumption this is equivalent to strict positivity of the corresponding invasion rates on its one-species deletions. When some potential supports lack a feasibility certificate, the verifier enumerates all nonempty positive-mass subsets. Within each such stratum it can use feasibility of each active support, propagate signs again, and apply the elimination. The other exact repulsion tests in the replay use growth portfolios, two-missing-species rings, or covariance. A class enters the manifest only if every possible component and every required mixture stratum passes.

For example, pattern 3aa168c08/382008008 has four possible root records. The following are the remaining support masks and a valid sequence of eliminated species. The same final loss-to-gain ring $0\to5\to2\to4\to0$ passes for all four.

| Support masks after peeling | Species eliminated |
| --- | --- |
| 27, 30, 43, 44, 45 | 1 |
| 22, 27, 43, 44, 45, 54 | 1, then 3 |
| 22, 27, 43, 46, 54 | 3 |
| 27, 30, 43, 46 | None |

The following command regenerates the closures for every whole-pattern key and repeats the class proof. It includes F1 and F2 as attracting controls. [Verified pattern list](condensed-growth.tsv) · [Whole-class replay](check_condensed_growth.py)

~~~sh
python research/six-species-classification/check_condensed_growth.py --workers 2 --scope-command /path/to/AnchorScopes.exe
~~~

### Removing infeasible root records

A further twenty classes pass when the root order constraints first exclude 116 impossible records. For each listed index the replay regenerates the corresponding support and growth literals, propagates their principal signs, and asks whether a single set of positive interaction magnitudes and resident abundances can satisfy the ordered-growth relaxation. The query tests root feasibility alone. Both Z3 and proof-checking cvc5 must return unsatisfiable before the record is removed. The verifier then rebuilds the compatible components among the surviving roots and applies the same feasibility-aware mixture proof as above. [Twenty canonical keys](filtered-condensed.tsv) · [Root indices](filtered-condensed-proofs.tsv) · [Independent replay](check_filtered_condensed.py)

~~~sh
python research/six-species-classification/check_filtered_condensed.py --workers 2 --z3 /path/to/z3 --scope-command /path/to/AnchorScopes.exe
~~~

## Scope and reproducibility

The frozen input is the two-mask projection of the 74 inclusion-minimal patterns in the 680-case frontier at Git commit b45c56056364e00ab418fb8416e9aa7eeff9a7c7. The closure scanner supplies candidate sets of supports and forced signs. For each closure record consisting entirely of four-resident supports, the replay tries every cyclic ordering, fixing the smallest support first. It requires a single possible expanding outsider at each node under the proposed itinerary, compatibility with the recorded signs, and a single cycle of distinct species under the loss-to-gain map. Duplicate copies of an ordered itinerary from different records count once per pattern.

| Nodes | Distinct candidate itineraries | Certified repelling or impossible |
| ---: | ---: | ---: |
| 3 | 11 | 11 |
| 4 | 27 | 27 |
| 5 | 2 | 2 |
| **Total** | **40** | **40** |

The five-node cases have keys c6528620/2028020 and c6528620/c2008000 and use the support masks $45,46,54,51,57$. The table counts itineraries. Other supports in the same class can form a larger recurrent component.

With the repository’s compiled AnchorScopes executable, run the following from its root. On a platform using Mono, put **mono** before the executable argument.

~~~sh
python research/six-species-classification/check_pair_cycles.py /path/to/AnchorScopes.exe
~~~

The replay checks the frozen input digest, regenerates all closures, exercises exact zero-loss and equality cases, and checks the attracting F1 and F2 patterns as controls. Lean verifies the local square estimate, product comparison, positive-mass contradiction, and strict square envelope. The executable replay checks the graph enumeration and polynomial coefficients. [Lean proofs](../../Maths/SixSpeciesClassification/PairCycle.lean) · [Coefficient verifier](pair_cycle.py) · [Historical replay](check_pair_cycles.py)
