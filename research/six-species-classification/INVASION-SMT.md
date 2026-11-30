# Exact real-algebra certificates for invasion graphs

Each certificate row identifies a sign pattern, the permitted coefficient family and the encoding used to exclude an invasion cycle. The first table closes the cases needed for the exhaustive seven-arc result. Two further tables add positive cases from the eight-arc and five-species searches. The six final certificates complete the proof of edge-minimality of the obstruction list. The mathematical implication from an acyclic graph to persistence, including zero invasion rates, is proved in the weak invasion graph argument. [Seven-arc result](invasion-certificates.tsv), [eight-arc search](invasion-eight.tsv), [denser five-species cores](invasion-dense-five.tsv), [edge-minimality](invasion-minimal.tsv), [weak invasion graphs](WEAK-GRAPH.md)

## Normalization and face polynomials

Positive diagonal changes of coordinates and positive rescaling of the per-capita equations preserve equilibrium supports and invasion signs. Row rescalings may change trajectories. They are used only to analyze invasion signs. First normalize the diagonal to \(-1\). For an exact pattern select an undirected spanning tree using nonzero directed entries. Scaling the coordinates recursively along the tree, and renormalizing the diagonal in every row, makes all tree magnitudes one. Every remaining nonzero magnitude is a free positive gain. Subpattern mode instead assigns a free nonnegative gain to every off-diagonal coefficient, which allows arbitrary deletions.

Let \(M=-A\) be the normalized matrix, \(x^*>0\) an interior equilibrium and \(r=Mx^*\). Homogeneity sets the last coordinate of \(x^*\) to one. Write \(D_S=\det M_{SS}>0\), including \(D_\varnothing=1\). For a missing species \(i\) at the formal equilibrium on support \(S\), define \(b_{S,i}\) to be \(D_S\) times its invasion rate. The bordered determinant in row order \((S,i)\) and column order \((S,k)\) gives

\[
b_{S,i}=\sum_{k\notin S}\det M_{(S,i),(S,k)}\,x^*_k.
\]

For \(i\in S\), its formal abundance on \(S\) is \(b_{S\setminus\{i\},i}/D_S\), by elimination of the other residents. Thus the same family of polynomials tests feasibility and all external invasion signs. These identities also hold on infeasible coordinate-plane equilibria. The alternate intrinsic-growth encoding leaves the entries of \(r\) free, writes \(b_{S,i}\) as the determinant of \(M_{(S,i),S}\) bordered with the vector \(r_{(S,i)}\), and imposes feasibility of the full support. All these determinants are ordinary sparse polynomials with integer coefficients. The generator uses cofactor expansion.

## Encoding a directed cycle

Use a Boolean marker for each nonempty proper support. Require at least one marker. Each marked support must be feasible, and it must have an outgoing edge to another marked support. A finite graph admits this assignment precisely when it contains a directed cycle. By default an edge \(S\to T\) requires nonnegative growth on \(T\setminus S\) at \(S\) and nonpositive growth on \(S\setminus T\) at \(T\). The strict versions require strictly positive growth on the gained species as proved in the weak graph argument. No strict inequality is imposed on lost species.

Two omissions reduce the size of the formula. The empty equilibrium cannot belong to a cycle, since every nonempty feasible support \(S\) contains a species with \(r_i>0\), by the P-matrix property applied to \(M_{SS}x_S=r_S\). An edge \(S\to T\subsetneq S\) would make \(T\) saturated on \(S\) as well as the feasible interior equilibrium on \(S\), contrary to uniqueness. Both exclusions are valid for weak and strict gains. An unsatisfiable query therefore rules out these cycles for every permitted realization. A satisfiable cycle query alone supplies no conclusion about permanence.

## Linear versions

The bordered-minor formulas are linear combinations of monomials \(z_{J,k}=x^*_k\prod_{j\in J}g_j\). Replace these monomials by independent positive real variables (nonnegative if a gain can vanish). This enlarges the search domain. To retain some information about products, form coefficient sums from slices of the bordered-minor polynomials. For any represented linear form \(F=\sum c_{J,k}z_{J,k}\) and any gain product \(g_L\) with disjoint indices, every represented copy \(\sum c_{J,k}z_{J\cup L,k}\) equals \(g_LF\) in a true realization. Copies with positive multipliers have identical signs, including at zero. The query asserts those sign equalities. Level two also applies this procedure to short sums and differences of forms. For optional gains, Boolean indicators record which gains are positive and guard the corresponding sign equalities. No equality of signs is required across a zero multiplier. All constraints in this relaxation belong to linear real arithmetic with Boolean connectives. Unsatisfiability of the relaxation implies unsatisfiability for the actual coefficients.

## Positive multipliers and explicit itineraries

The positive-multiplier encoding also permits repeated factors and introduces any missing moment. For a specified degree \(d\), take each invasion numerator \(b\) and each gain monomial \(g^u\) of total degree at most \(d\). Replace every product \(x_k^*g^v\) occurring in these polynomials by one shared variable \(h_{v,k}\). In a real system all the \(g^ub\) have the sign of \(b\) when the multiplier is positive. At a vanishing multiplier the product is zero. These are linear sign constraints after lifting. Every genuine cyclic realization assigns values to all lifted variables, so an unsatisfiable lifted query certifies universal acyclicity. The complete eight-interaction search uses this extension and alternative choices of normalization tree. [Gain lift](gain_lift.py), [eight-interaction certificates](invasion-eight-extra.tsv)

The itinerary encoding first enumerates every candidate simple cycle surviving the sign tests in the weak-graph proof. It deletes edges whose endpoints are not mutually reachable and lists cycles starting at their least support mask. For each listed itinerary it collects all resident feasibility inequalities, strictly positive gained rates and nonpositive lost rates. It removes constant truths, inequalities implied by an identical one, and branches that contain a contradiction. A branch containing every requirement of a smaller branch may also be dropped from the disjunction. For each remaining branch, every required inequality is imposed on the numerator and on its positive-monomial multiples through the selected degree. Unsatisfiability of their disjunction excludes every candidate itinerary. The finite search aborts if its work limit is reached. A partial enumeration cannot produce a verdict. [Itinerary generator](itinerary_query.py), [combinatorial sign tests](WEAK-GRAPH.md)

## Running the checks

Anchored expansions additionally express the same numerators using the resident densities and missing rates at each visited support. Holding the normalized gains fixed, the rational checks compare these expansions against independent linear equilibrium solves as well. The nine-interaction table records certificates for 6,031 candidate six-species cores. [Anchored expansions](ANCHOR-CUTS.md), [nine-interaction certificates](invasion-nine.tsv)

Run the following standard-library audit. It compares every missing-species polynomial and every resident abundance with a separate rational linear solver on six control patterns, including zeroed optional gains. It independently checks the seven-arc flower's direct scalar formulas on all 63 proper supports.

    python check_invasion.py

To replay all rows, install the Z3 executable and the cvc5 Python bindings, then run

    python check_invasion.py --z3 /path/to/z3 --cvc5

For example, to replay just the complete seven-arc result and its satisfiable controls, append the option shown below.

    --table invasion-certificates.tsv

The two solvers must agree with the expected answer. The cvc5 run enables its internal proof checks. The replay fails on inconclusive answers, timeouts and diagnostics. The rational nonpermanent examples \(M_1\), \(W_6\), \(N_1\) and \(N_2\) supply positive controls for satisfiability, including the normalization of the original coefficients. These real-arithmetic checks use external solvers. The Lean files cover the algebra and finite implications identified in the paper.
