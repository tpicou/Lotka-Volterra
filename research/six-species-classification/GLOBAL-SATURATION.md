# A zero-growth boundary measure in a permanent six-species system

A boundary equilibrium mixture with zero growth in every species can occur in a permanent Lotka–Volterra realization. In the example below, the mixture even has the same mean abundance as the positive equilibrium. The strict-gain invasion graph is acyclic, and its separate recurrent components allow different positive invasion weights.

Take \(z=(1,1,1,3,1,4)\), \(r=-Az\), and
\[
 A=\begin{pmatrix}
 -1&0&0&0&0&-5\\
 0&-1&0&4&0&0\\
 0&0&-1&0&7&-1\\
 0&-4&0&-1&-4&0\\
 0&0&-1&5&-1&-9\\
 2&0&1&0&0&-1
 \end{pmatrix}.
\]
A second realization replaces the zero in row two, column six by \(+1\) and again sets \(r=-Az\). Their canonical mask pairs are `54c4b0220:548010200` and `5cc4b0220:548010200`, respectively.

For either matrix let \(y^S\) be the proper resident equilibrium with support \(S\), with its absent coordinates set to zero. Normalize the integers in the corresponding mass column by their sum.

| Support, species numbered 1–6 | Mask | First realization | Second realization |
|---|---:|---:|---:|
| 1, 6 | 33 | 5,412,015 | 61,126,065 |
| 1, 2, 4, 6 | 43 | 16,504,110 | 181,545,210 |
| 5, 6 | 48 | 1,322,937 | 14,941,927 |
| 1, 4, 5, 6 | 57 | 457,380 | 1,731,730 |
| 3, 4, 5, 6 | 60 | 8,212,468 | 90,937,008 |
| 2, 3, 4, 5, 6 | 62 | 634,370 | 5,213,340 |
| **Sum** | | **32,543,280** | **355,495,280** |

For the resulting weights \(w_S\), direct substitution gives
\[
 \sum_S w_S y^S=z,\qquad
 \sum_S w_S (r+A y^S)=0.
\]
Each point mass on a resident equilibrium is invariant. Their convex combination is therefore a boundary invariant measure with all six mean growth rates equal to zero. It precludes a single strict positive-average inequality on the entire boundary.

For each realization all principal minors of \(-A\) are positive. The positive off-diagonal arcs form an acyclic graph, giving a compact absorbing region by successive scalar logistic bounds. The strict-gain graph on the 22 feasible proper equilibria has 82 edges. The certificate supplies a topological order and checks every edge, including gains in several species and losses with zero invasion rate. The acyclic invasion theorem thus proves permanence of each specified realization. The sampled support equilibria lie in distinct components of the strict-gain graph. A proof applying growth conditions separately inside recurrent components retains the distinction between them. [Face induction and the strict-gain theorem](WEAK-GRAPH.md)

The zero-growth law belongs to the relative interior of a five-dimensional simplex of growth vectors. Indeed, all six supports contain species six, so their sixth growth coordinate vanishes. Stack the first five growth coordinates of each equilibrium as a column and append a final row of ones. The resulting six-by-six matrix is nonsingular in both examples. Small changes of the six weights with zero total mass can consequently move the mean growth in any direction in this five-dimensional space. In particular each of the five coordinate axes admits another strictly positive law on exactly the same supports, with negative mean growth in that species and zero growth in the other five.

Run `python check_global_saturation.py` to reproduce the complementarity, rational weighted means, five one-axis perturbations, principal determinants, complete feasibility list and strict-gain order for both matrices. This check concerns the two concrete realizations. A sign-permanence verdict requires the universal argument for its entire sign pattern. [Rational data](global-saturation-control.json) · [Exact verifier](check_global_saturation.py)
