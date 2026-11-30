# An absorbing comparison closes H04 and H12

Both H04 classes in Package D and the 16-interaction H12 minimum are qualitatively permanent under the six-species census hypotheses. This completes all nine Package D classes. [Class register](../../driver-mixtures.tsv) · [Census counts](census.json)

| Canonical class | Host | Roots removed by comparison | Grouped exclusions | Proper-carrier feasibility exclusions |
| --- | --- | ---: | ---: | ---: |
| 363c98420:40c10400 | H04 | 4 | 8 | 0 |
| 763c98420:440c10400 | H04 | 10 | 16 | 2 |
| 5e9c72c20:440430c00 | H12 | 14 | 3 | 0 |

## Inferring the comparison from a resident community

Use zero-based indices. Write $G_s(x)=r_s+\sum_t a_{st}x_t$. Rows $i,j$ have negative diagonals, nonnegative coefficients on one another, and just one common external input $k$. Its two coefficients have the same nonzero sign. Write $b_s=|a_{sk}|$. The external input cancels exactly, giving

$$
G_i/b_i-G_j/b_j=\Delta-K_i x_i+K_jx_j,\qquad
\Delta=r_i/b_i-r_j/b_j,
$$

where $K_i=-a_{ii}/b_i+a_{ji}/b_j>0$ and $K_j=a_{ij}/b_i-a_{jj}/b_j>0$.

Suppose a feasible community $A$ contains $i$ and omits $j$, and $G_j(y^A)\le0$ at its positive resident mean. Since $G_i(y^A)=0$, substitution gives $\Delta=K_i y_i^A-G_j(y^A)/b_j>0$. This also proves a strictly positive offset when the measured growth is exactly zero.

For positive populations, let $L=\log(x_i)/b_i-\log(x_j)/b_j$. Its derivative is the displayed affine difference. On a compact forward-invariant absorbing set let $M\ge1$ bound $x_j$, and choose $c>0$ with $K_icM^{b_i/b_j}<\Delta/2$. Wherever $x_i\le c x_j^{b_i/b_j}$ the derivative exceeds $\Delta/2$. Each positive trajectory crosses the threshold in finite time if it starts below it. The same inward derivative at the wall and coordinate-face invariance make the undivided region $x_i\ge c x_j^{b_i/b_j}$ forward invariant inside the absorber. Consequently every support in its boundary attractor that contains $j$ also contains $i$. [Row comparison](../../ROW-COMPARISON.md) · [Restricted invasion test](../../SHARED-DRIVER.md)

For a fixed realization take the intersection of the absorbing regions for all qualifying ordered pairs with strictly positive offset. There are finitely many, and the region is common to all positive trajectories of that realization. Every realized simple cycle in its boundary graph must still occur in the original scanner output. If a proposed root contains $A$ as above and a community $B$ with $j$ present and $i$ absent, that root cannot occur in the restricted graph. The argument places no restriction at an offset tie unless the actual root supplies the strict offset proof. All roots without that proof receive their own replay.

The proper-facet hypothesis of the restricted invasion test is checked before the comparison. Any proper-carrier root either fails sign propagation or receives a separate arithmetic feasibility refutation. For a surviving restricted root the original compatible-component envelope still contains its entire restricted component. A grouped query there constrains the actual root and the positively weighted supports of a candidate optimal mixture. Thus its refutation covers the restricted component. The strict average-growth criterion on every restricted component gives permanence for the original positive trajectories. [Component theorem](../../SHARED-DRIVER.md) · [Grouped query hypotheses](../../PRICED-MOMENTS.md)

## Application and physical control

In the four H04 roots of the minimum that needed new work, the witness is $(i,j,k,A,B)=(3,2,5,41,37)$. Community 41 has resident species 3 and nonpositive growth of species 2. Community 37 contains species 2 alone of the pair. The same witness handles the corresponding roots of the H04 host. In H12 the pair is 1 and 2 with driver 5. The two directions are verified separately from their respective root signs. [All root witnesses](../../driver-mixture-proofs.jsonl)

The H04 minimum also has an integer realization in which all communities of roots 4 and 6 are feasible and all recorded signs hold. With intrinsic vector equal to minus the row sums, the full equilibrium is the all-ones vector. On the four supports 18, 37, 41 and 56, weights proportional to 80, 77, 1150 and 23 give strictly negative growth in every row. This explains why a direct exclusion of these physical mixtures fails. The comparison instead excludes community 37 from the region eventually entered by positive trajectories. Matrix and weights

## Reproduction

From the classification directory, compile the scanner [as described in the reader-guide replay](../../ORDERED-MIXTURES.md#replay-the-reader-guide-class). With the cvc5 Python package installed, run

~~~sh
python -O check_eleven_mixtures.py --package driver --z3 PATH_TO_Z3 --scope-command PATH_TO_ANCHORSCOPES
~~~

For a Mono executable, pass `--scope-command mono PATH_TO_ANCHORSCOPES`.

## Lean proof

The theorem `opposite_support_excluded` starts from the physical resident equation, the weak invasion guard and the two per-capita equations with a shared signed driver. It proves that a positive donor coordinate at a limit of a bounded positive trajectory forces a positive protected coordinate. The intermediate theorem `abundance_wall` gives one coefficient for all positive trajectories with the same donor bound, proves finite entry, and proves forward invariance along each such trajectory. The finite replay identifies the 28 roots that supply the physical guards. [DriverOrder.lean](../../../../Maths/SixSpeciesClassification/DriverOrder.lean)
