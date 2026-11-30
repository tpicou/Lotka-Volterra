# Grouped discriminants for occupation polynomials

For the classes in `grouped-discriminants.tsv`, a negative coefficient occurs in the general polynomial for a principal minor of the occupation matrix. Products of two positive polynomial groups bound all such negative terms together. The same argument holds on every face of the occupation simplex, including measures that assign zero mass to some candidate supports.

## Occupation matrix

Write \(M=-A\) in the positive row and coordinate normalizations of `invasion_query.setup`, let \(z>0\) be the full equilibrium, and put \(D_S=\det M_{SS}>0\). If \(y^S\) is the equilibrium on support \(S\), write \(D_S f(y^S)=L_S z\). A resident row of \(L_S\) and a resident column of \(L_S\) both vanish. The missing-by-missing block is the Schur complement of \(M_{SS}\), multiplied by \(D_S\). For masses \(\mu_S\geq0\), set \(w_S=\mu_S/D_S\) and \(K=\sum_S w_S L_S\). The occupation growth vector equals \(Kz\). The determinant expansion uses unrestricted positive non-tree gains and nonnegative masses.

Let \(U\) contain each species missing at some positive-mass support. The remaining rows and columns of \(K\) vanish. The verifier proves that every nonempty principal minor of \(K_{UU}\) is strictly positive. The matrix theorem `PrincipalGrowth.positive_growth` then gives \((Kz)_i>0\) for some \(i\in U\). Thus no mixture on the tested resident family is saturated. The published rooted-cycle criterion applies this statement to each possible recurrent boundary component. The exhaustive cycle enumeration, the invariant-measure reduction and their relationship to the flow have the verification status described in the six-species paper.

## Polynomial certificate

Write a principal minor as \(D(g,w)=\sum_\alpha P_\alpha(g)w^\alpha\), with positive gain variables \(g\). For each coefficient containing a negative monomial, collect the absolute values of those monomials in \(N_\alpha(g)\). Write \(N=\sum_\alpha N_\alpha(g)w^\alpha\). The verifier selects one positive mass coefficient at exponent \(\beta\) and reserves terms from it to form \(B\). For each pair \(\alpha,\alpha'\) occurring in \(N\), it reserves positive terms in the mass coefficient at \(\alpha+\alpha'-\beta\) to form \(A\). These mass coefficients are disjoint from \(B\). A term needed by several product contributions is reserved only once.

The checker verifies every coefficient of \(4AB-N^2\) at which \(N^2\) is nonzero. The other coefficients are nonnegative because \(A\) and \(B\) have nonnegative coefficients. This yields \(N^2\leq4AB\leq(A+B)^2\). The remaining terms form a coefficientwise nonnegative polynomial \(R\) with \(D=A+B-N+R\). Strict positivity follows wherever a term in \(R\) survives. For each nonempty subset of the proposed supports the checker tests for a surviving term in every principal minor of the active block. A mass with exponent zero imposes no positivity requirement. The Lean module `Maths.SixSpeciesClassification.GroupedDiscriminants` verifies the scalar inequality and the strict-remainder implication. Python verifies determinant coefficients, sparse polynomial products and the finite support enumeration using exact integer arithmetic.

## Exact control

For the canonical class `14a528c20:a120020`, the checker uses an explicit rational matrix and the strictly positive equilibrium \(z=(5,13,5,21,47,6)\). The six supports
\[
22\longrightarrow30\longrightarrow60\longrightarrow41\longrightarrow43
\longrightarrow51\longrightarrow22
\]
all have feasible equilibria, strictly positive entry rates and strictly negative exit rates at the indicated edges. These are support masks in the canonical zero-based species order, with the least significant bit for species zero. In the full mixed determinant the coefficient of \(w_{22}^2w_{41}^2w_{51}w_{60}\) is \(-15\,878\,184\,246\). The checker obtains this value a second way by summing the 180 distinct assignments of those supports to the six matrix rows. Its ordinary single-coefficient sign therefore fails even on a realization with all six resident equilibria feasible. The grouped test proves positivity of every needed principal minor nevertheless.

## Replay

Build the repository's `AnchorScopes.cs` enumerator as in the six-species census instructions. From this directory run the following command, substituting the actual executable path.

```text
python check_grouped_discriminants.py --scope-command /path/to/AnchorScopes.exe
```

The checker regenerates the itinerary list for each canonical class, applies the signed-principal-minor implications, and reconstructs the compatible components before comparing them to the component manifest. It also checks the rational example and rejects the three-support attracting-cycle control T1. The verifier uses the Python standard library. The standalone Lean module builds with `lake build Maths.SixSpeciesClassification.GroupedDiscriminants`.
