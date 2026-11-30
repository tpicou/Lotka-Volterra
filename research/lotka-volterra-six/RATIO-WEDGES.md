# Choosing the abundance-ratio exponent

For one realization and a surviving collection of feasible boundary supports, species $j$ forces the presence of $i$ if some exponent $p>0$ satisfies

$$
\lambda_i(S)>p\lambda_j(S)
$$

on every surviving support missing $i$. A resident species has rate zero. The resulting lower bound on $x_i/x_j^p$ proves the implication. The exponent may depend on the realization. [Ratio persistence theorem](SUPPORT-RATIOS.md)

Write $x_S=\lambda_i(S)$ and $y_S=\lambda_j(S)$. A support with $x_S\le0\le y_S$ rules out all exponents. In its absence, each support with $y_S>0$ imposes a strictly positive upper bound $p<x_S/y_S$. Each support with $x_S,y_S<0$ imposes a lower bound $p>x_S/y_S$. The remaining inequalities hold for all $p>0$. Since there are finitely many supports, the only other failure is a lower support $S$ and an upper support $T$ satisfying

$$
x_S y_T-x_T y_S\le0.
$$

Equality obstructs the strict interval. The same test applies at each step of support elimination. If a retained support contains $j$ and omits $i$, at least one of the two failure conditions must hold. [Generator](invasion_ratio_wedges.py)

Let $D_S=\det(-A_{SS})>0$ and $a_{S,i}=D_S\lambda_i(S)$. Multiplying the displayed wedge by $D_S D_T$ preserves its sign. Its numerator is a polynomial in the positive equilibrium coordinates and nonnegative interaction magnitudes. The union and intersection of two square-free gain masks record which gains appear at least once and which appear twice in their product. The unordered species pair records the two equilibrium factors. Combining terms before taking signs preserves cancellations. When all coefficients have one sign and at least one term has a strictly positive magnitude, that sign excludes the opposite orientation. Level one assigns one shared variable to each product monomial. Level two fixes the last equilibrium coordinate at one by a common change of density units, identifies equal linear and quadratic monomials, tests nonnegativity of squares of invasion numerators and preserves numerator signs under multiplication by positive equilibrium coordinates.

The exact unit-equilibrium certificate scales every positive equilibrium density to one, fixes the diagonal by positive row scalings and allows all prescribed arc magnitudes to vary. All gain moments are strictly positive for an exact pattern. One-signed Schur paths give strict order when a nonzero path exists and the newly added resident has nonzero density. [Coordinate normalization](HYBRID.md) · [Exact query replay](check_invasion.py)

## Signed subpatterns

The optional-arc query lets each off-diagonal magnitude take any nonnegative value, including zero. Consequently, one UNSAT result covers the host and every matrix obtained by deleting any subset of its signed arcs. The determinant comparison uses a strict sign only when a term survives every allowed deletion. The proof cores in the family table replay in Z3 and in cvc5 with proof checking enabled. [Certified families](invasion-wedge-families.tsv) · [Query generator](invasion_ratio_wedges.py) · [Replay](check_invasion.py)
