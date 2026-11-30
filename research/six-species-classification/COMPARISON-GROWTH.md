# Comparing resident abundances with an endpoint occupation mean

Let \(f(x)=r+Ax\) and write \(y^S\) for the unique feasible equilibrium of resident support \(S\). Write \(\lambda(S)=f(y^S)\). Take one fixed dissipative realization with positive equilibrium \(z\), strictly negative diagonal, and \(-A\) a P-matrix. Assume the proper-facet Morse decomposition and the endpoint occupation criterion of the six-species paper. These hypotheses hold at the point where the census invokes this test.

Suppose a simple cycle of actual boundary connections occurs in a limiting internally chain transitive set obtained from a failure of uniform weak persistence. On a connection \(S\to T\), fix a point whose support contains \(E=S\cup T\). The endpoint criterion supplies an invariant occupation measure on that same limiting set, with mean growth zero in \(E\) and nonpositive elsewhere. Each ergodic component has the mean of a feasible resident equilibrium. Enumerate every nonempty subset \(V\) of the containing component as the set of nodes receiving strictly positive weight. Thus some \(\pi_S>0\) with \(\sum_{S\in V}\pi_S=1\) would give
\[
 \bar y=\sum_{S\in V}\pi_S y^S,\qquad \bar\lambda=f(\bar y)=\sum_{S\in V}\pi_S\lambda(S).
\]
The containing component uses compatible cycle records closed under vertex overlap. An occupation measure may assign zero weight to nodes of the original cycle and positive weight to other nodes in that component.

## Signed linear dependence

Set \(G=[I;A]\), stacking two matrices vertically. The following twelve-dimensional vectors all belong to the image of \(G\):
\[
 v_S=(y^S-\bar y,\lambda(S)-\bar\lambda),\quad
 v_*=(z-\bar y,-\bar\lambda),\quad
 v_{ST}=(y^S-y^T,\lambda(S)-\lambda(T)).
\]
In the last expression allow \(T=*\), with \(y^*=z\) and \(\lambda(*)=0\). For every increasing seven-row subset \(J=(j_0,\ldots,j_6)\), each such vector satisfies
\[
 \sum_{k=0}^{6}(-1)^k\det G_{J\setminus j_k}\,v_{j_k}=0.
\]
Indeed, the determinant of \([G_J\mid v_J]\) vanishes because its last column is a linear combination of the other six. Expansion down the last column gives the identity.

For an ordered six-row basis, expand along the rows from \(I\). The remaining minor is a signed square minor of \(A\). A principal minor has sign \((-1)^{|I|}\) by the P-matrix hypothesis. All other minors are bounded by the signs in their Leibniz expansions. Terms of both signs allow the full set of possibilities, including zero. If a candidate sign vector makes at least one cofactor summand strictly positive and all the others nonnegative, discard it. Apply the same test with signs reversed. A coefficient of unknown sign multiplying a nonzero coordinate prevents exclusion by that relation. A zero coordinate always gives a zero term.

## Consistency between points

The checker considers every exact choice of the strictly negative coordinates of \(\bar\lambda\) outside \(E\). A species resident at every node of \(V\) has zero mean growth. The support of \(\bar y\) is the union of the supports in \(V\). When \(|V|>1\) and species \(i\) is present at exactly one node \(S\), \(y_i^S>\bar y_i\). These observations, together with the cycle's strict or nonpositive invasion literals and the known zero growth in resident rows, restrict each \(v_S\) and \(v_*\). The same support and invasion signs restrict \(v_{ST}\).

Two consistency conditions permit further deletion of individual labels.

* In every coordinate, \(\sum_{S\in V}\pi_S v_S=0\). If one node has a strictly positive coordinate, some other node has a strictly negative coordinate. Interchanging signs gives another necessary condition. The reference point \(*\) carries no mass in this test.
* For each pair \(S,T\), including the full reference point, \(v_{ST}=v_S-v_T\). In each coordinate retain only signs realized by some scalar triple \(a,b,a-b\) among the current possibilities. Signs alone determine the difference when one entry vanishes or the entries have opposite signs. Two positive entries, or two negative entries, allow all three difference signs.

Repeated deletions preserve the signs of every actual realization and terminate because each domain is finite. An empty domain excludes the active collection \(V\) for that choice of mean growth. If all choices fail on every \(V\), the edge with protected residents \(E\) is impossible. A branch is exhausted when deleting its certified edge unions leaves no directed cycle visiting every node of that simple-cycle record once. The test applies separately to every surviving complete path-enumeration record. This proves sufficiency. Surviving label sets need not be realizable.

## Shared minor signs

For a fixed realization, a given six-row determinant of \(G\) has one sign across all equilibrium pairs, all occupation means and all edges. Split into the three possibilities positive, negative and zero. Recompute the seven-row relations inside each branch. The union of blocked edges can differ between branches. Each branch independently prohibits every directed cycle through all the nodes of the root.

One may also share signs across distinct determinants with the same normalized polynomial. Divide each row \(i\) of \(A\) by \(-a_{ii}>0\), giving diagonal entries \(-1\). The determinant of any selected basis changes only by a positive row factor. Expand its minor in independent positive off-diagonal magnitudes, factor the largest common monomial, and orient the first remaining coefficient positively. For two equal resulting polynomials the signs agree up to the recorded orientations. Testing all three signs includes realizations at a zero. The proof table uses `D` for an actual determinant split and `L` for this normalized-polynomial split.

## Reproduction

Compile the project's `AnchorScopes.cs`, `AnchorArithmetic.cs`, and `AnchoredItineraries.cs` together. With the resulting executable, run

```text
python check_comparison_growth.py --scope-command PATH_TO_AnchorScopes --workers 2
```

Under Mono, pass `mono PATH_TO_AnchorScopes.exe` to `--scope-command`. The checker uses Python's standard library and the project's exact sign and path routines. It regenerates the cyclic path literals from the signed masks before processing the decimal protected-species unions in `compare-growth-proofs.tsv` for the canonical lookup `compare-growth.tsv`. The 75 classes in the manifest require 574 rooted-cycle checks and 30,562 active-stratum tests. The additional three classes use a shared determinant split. The first five controls come from the rational attracting-cycle example N1. For each of its five noncommon species in turn, the checker solves exactly for strictly positive weights with mean growth \(-1\) in that row and zero in all other rows, then verifies that the sign tests preserve this mixture. Normalizing the weights preserves these signs. A second set of five controls uses the same intrinsic rates with the entry in row one, column two of N1 set to \(1/100\). The checker verifies each principal sign, feasibility of the full and component equilibria, and the exact positive occupation weights. It checks the conditional rules at a mixed minor whose actual rational sign is evaluated directly. The Lean declarations `Farkas.cofactor_column_zero`, `Farkas.oriented_image_relation`, and `Farkas.impossible_oriented_image` verify the cofactor identity and its sign contradiction. The finite sign-domain propagation and the 75-class replay run in Python.


## Filtering infeasible rooted cycles

The second lookup uses both feasibility and endpoint comparisons. For every index declared infeasible, form the order constraints on the equilibrium abundances at the rooted cycle and the additional supports whose resident abundances the principal sign test forces to be positive. The query contains the shared orders of the positively scaled inputs to each growth row. It uses the formal equilibrium equations and omits assumptions about an occupation mean. Both Z3 and proof-checking cvc5 must return UNSAT. Consequently the selected cycle is impossible in any realization of that root's necessary signs. All surviving proper-facet cycles must be excluded in this step. [Ordered-mixture relaxation](ORDERED-MIXTURES.md)

For the remaining full-carrier records, the endpoint test can remove roots in sequence. Initially every actual simple cycle of a limiting internally chain transitive set is represented. Suppose a previously verified step removed a record. No limiting set from failure of persistence can contain an actual cycle represented by that removed record. Hence every actual cycle in any remaining limiting set still lies among the retained records. Their compatible overlap closure contains the support of every invariant occupation measure on that limiting set. Applying the signed-comparison test to this smaller closure removes the next record. The checker keeps the original indices even when different records have the same node set.

The filtered table contains 13 classes. Replay checks 298 infeasible rooted records in both solvers, then 42 further cycle cuts with 1,350 support-stratum comparisons. With the Python cvc5 module and a Z3 executable installed, run

```text
python check_filtered_comparison.py --scope-command PATH_TO_AnchorScopes --z3 PATH_TO_Z3 --workers 2
```
