# A species reached along paths of one sign

Consider \(\dot x_i=x_i(r_i+(Ax)_i)\), with a strictly positive equilibrium \(z\). Draw an arrow \(j\to i\) with the sign of \(A_{ij}\) for each nonzero off-diagonal entry. A simple path visits each vertex at most once. Its sign is the product of the signs of its arrows.

**Theorem.** Suppose the diagonal of \(A\) is negative and each simple directed cycle has exactly one negative arrow. If every other vertex can reach a vertex \(c\) and all nonempty simple paths ending at \(c\) have the same sign, the pattern is qualitatively permanent. The conclusion includes realizations with zero invasion rates and holds in any finite dimension.

## Positive paths

Write \(M=-A\), \(D_J=\det M_{JJ}\), and \(D_{\varnothing}=1\). The cycle assumptions give \(D_J>0\) and a compact absorbing set. Fix the row of weights \(p^\top=e_c^\top M^{-1}\). Then

\[
 p^\top(r-Mx)=z_c-x_c.
\]

For \(i\ne c\), the numerator of \((M^{-1})_{ci}\) is a sum over the simple paths from \(i\) to \(c\). Each path contributes the product of its entries in \(A\), multiplied by the principal minor on the unused vertices. To see this, expand the inverse cofactor along permutations. The unmatched row and column select a path and the remaining permutation contributes the residual principal determinant. The cofactor sign and the permutation sign on the path cancel the minus signs in its entries from \(M=-A\). Equivalently, the formula follows by successively solving the \(c\)-row of the adjugate identity via principal deletions. Thus every term is positive and the reachability condition gives at least one. The diagonal entry is \(D_{[n]\setminus\{c\}}/D_{[n]}>0\), so \(p\) is strictly positive. [Hofbauer, Kon and Saito, Lemmas 6.2 and 6.3](https://www.cc.miyazaki-u.ac.jp/konr/pdf/Hofbauer_Kon_Saito_2008_JMB.pdf)

Let \(y\) be a boundary equilibrium on resident set \(J\), and \(K\) its nonempty complement. If \(c\in K\), then \(z_c-y_c=z_c>0\). If \(c\in J\), subtracting the two resident equilibrium equations gives

\[
 z_c-y_c=\sum_{k\in K} b_k z_k,\qquad
 b_k=-\big(M_{JJ}^{-1}M_{Jk}\big)_c .
\]

Since \(-M_{jk}=A_{jk}\) for \(j\in J,\ k\in K\), the inverse expansion on \(J\) gives

\[
 D_J b_k=
 \sum_{\substack{\pi:k\to c\\ V(\pi)\setminus\{k\}\subseteq J}}
 \left(\prod_{j\to i\in\pi} A_{ij}\right)D_{J\setminus V(\pi)} .
\]

The sum is over simple paths. Its terms are positive, so \(b_k\ge0\). Start a path from any missing vertex to \(c\) and take its last vertex \(k\) outside \(J\). The remaining path occurs in this sum, giving \(b_k>0\). Hence \(z_c-y_c>0\) on every proper feasible support.

For each ergodic invariant measure on the absorbing boundary, the mean density is an equilibrium with the same resident set. Indeed, boundedness and invariance give zero mean per-capita growth for each resident by applying the flow to \(\log(x_i+\epsilon)\) and sending \(\epsilon\) to zero. Affineness then gives the equilibrium equations. The weights above therefore give strictly positive mean growth for every such measure. This verifies Jansen's average-Lyapunov criterion with \(V=\prod_i x_i^{p_i}\), proving uniform persistence. The compact absorbing set gives the upper bound. The graph hypotheses hold for every realization of the pattern, which proves the theorem. [Jansen, 1987](https://doi.org/10.1007/BF00277165) · [Average-growth argument](POSITIVE.md) · [Patel and Schreiber, Theorem 1](https://doi.org/10.1007/s00285-017-1187-5)

## Negative paths

First consider a feasible boundary equilibrium \(y\) on a support \(J\) missing \(c\), and put \(K=[n]\setminus J\). The vector of invasion rates on \(K\) is \(S z_K\), where

\[
 S=M_{KK}-M_{KJ}M_{JJ}^{-1}M_{JK}.
\]

The diagonal entry \(S_{cc}=D_{J\cup\{c\}}/D_J\) is positive. For \(k\in K\setminus\{c\}\), the entry \(-D_JS_{ck}\) is the sum of the products along simple \(k\to c\) paths with interiors in \(J\), weighted by positive principal minors on the unused vertices of \(J\). All those path products are negative, so \(S_{ck}\ge0\). Hence \((S z_K)_c\ge S_{cc} z_c>0\). Every invariant measure supported where \(c\) is absent has strictly positive mean \(c\)-growth by the averaging argument above. The one-species average-growth test gives a compact forward-invariant absorbing set for positive trajectories on which species \(c\) has a uniform positive lower bound. [Schur path formula and one-species persistence](POSITIVE.md)

On this restricted set, each ergodic boundary measure has a proper resident support \(J\) containing \(c\). For its mean equilibrium, the path formula for \(b_k\) gives \(b_k\le0\) for every missing species and \(b_k<0\) for at least one. Thus \(y_c>z_c\). Take \(q^\top=-e_c^\top M^{-1}\). All entries \(q_i\) with \(i\ne c\) are strictly positive by the inverse path formula. The \(c\)-entry can be assigned any positive value because the mean \(c\)-growth vanishes on this restricted set. With this replacement, the weighted mean growth on the measure is \(y_c-z_c>0\). The average-growth test on the restricted set supplies positive lower bounds for every species.

## The seventeen-interaction pattern

Use zero-based labels and write successive recipient rows as

\[
 \texttt{-000-+/0-++--/00-+--/000---/+000-+/0+++--}.
\]

Take \(c=4\). It receives positive arrows from 0 and 5. Inside \(\{1,2,3\}\), every arrow is positive and points from the higher label to the lower. Each of these three vertices has a positive arrow to 5. From 5 a simple path to 4 can go directly or through 0, using only positive arrows. A path from 5 into \(\{1,2,3\}\) would have to return to 5 before reaching 4, repeating a vertex. An arrow out of 4 also cannot belong to a simple path ending there. This exhausts all routes. There are respectively \(1,2,4,8,2\) nonempty simple paths to 4 from \(0,1,2,3,5\). All are positive. The verifier checks the cycle hypothesis as well.

## Exact replay

Lean proves the inverse-row identity, both strict resident abundance inequalities, and positive invasion from the nonnegative Schur row with positive diagonal. For the seventeen-interaction representative, it also checks every simple path ending at 4, proves that all six vertices reach 4, and verifies the one-inhibitor condition on every simple cycle. The determinant expansion and the passage from invariant measures to permanence are given above. [Lean statements](../../Maths/SixSpeciesClassification/PositivePath.lean)

Run `python check_resource_rank.py` in this directory. For each pair of masks, the verifier searches every simple path and cycle. Independently, it expands determinants by permutations directly from the signs of \(M\). It checks positivity of every principal determinant, the signs of all six inverse cofactors in row \(c\), and the weak signs of all Cramer numerators \(D_J b_k\) with at least one strict numerator on every proper \(J\) containing \(c\). In the negative-path case, it also checks the Schur invasion coefficients on every support missing \(c\). Each determinant check requires every nonzero signed monomial to have the claimed sign. Both checks apply to all strictly positive magnitudes of the nonzero entries. [Verifier](check_resource_rank.py) · [Certified signed masks](resource-rank.tsv)

## Permanent realizations with cyclic invasion graphs

Five further sixteen-interaction patterns each admit integer coefficients for which the system is permanent and its boundary invasion graph contains a directed cycle. Each listed edge has strictly positive growth for every gained species at its source and strictly negative growth for every lost species at its target. Adjacent supports have proper union. These edges are defined by rates at equilibria. Existence and stability of a connecting heteroclinic orbit require additional dynamical arguments. [Graph and connection definitions](WEAK-GRAPH.md)

For each fixed realization, put \(r=-Az\) using the supplied positive integer vector \(z\). Enumerate all 63 proper supports and solve their resident equations exactly. The supplied positive weights give strictly positive weighted growth at every feasible boundary equilibrium. The average-Lyapunov criterion therefore proves permanence for each of these five systems despite its cyclic graph. In three systems all six weights are one. The other two admit weights \((1,2,1,2,1,1)\) and \((4,1,4,4,4,1)\). The qualitative classification would require a verdict covering every admissible choice of coefficients for each pattern. Run `python check_portfolio_paths.py --controls-only` to reproduce the tests. [Five integer realizations](sixteen-cycle-controls.json) · [Exact replay](check_portfolio_paths.py)
