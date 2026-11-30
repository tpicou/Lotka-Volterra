# One optimizing mixture, several population means

The six patterns in [priced-moments.tsv](priced-moments.tsv) have a common
certificate construction. It combines the optimizing growth price with the
ordinary population mean and each resident-weighted mean. The same optimizing
probability is used throughout. This note states the mathematical implication
and the exact scope of the verification.

Rows of an interaction matrix receive effects from columns. All diagonal
entries are negative. A positive verdict assumes a positive equilibrium and
quantifies over every choice of the prescribed nonzero interaction magnitudes.

## Reduction to one finite mixture

Fix a realization and one recurrent boundary component in the face
decomposition described in [the paper](supplement/supplement.typ). Write its realized community
supports as C. At a community S, let y^S be the population mean and
G^S = r + A y^S its growth column. The resident coordinates have positive
population and zero growth; absent coordinates have zero population. This also
holds for the means of ergodic resident measures. The positive principal minors
of -A make the resident mean unique on each support.

It suffices to exclude a probability w on C with G w ≤ 0 coordinatewise.
Indeed, if the convex hull of the finitely many growth columns misses the
nonpositive orthant, strict separation gives q ≥ 0 with q·G^S > 0 for all S.
A sufficiently small positive perturbation of q makes every coordinate
positive while preserving these finitely many strict inequalities. The
boundary-component permanence argument then applies. This dynamical reduction
is a written proof, not a claim made by the arithmetic solver.

The cycle enumerator retains the necessary growth signs of every possible
realized simple cycle. Fixing one such root, repeatedly joining compatible
cycles that intersect the accumulated support set gives a collection containing
its entire realized strongly connected component. A closed walk through any
vertex decomposes into overlapping simple cycles, which proves this covering
property. The collection can be larger than the realized component. Only root
communities and selected communities are required to satisfy resident equations
in the formulas. Extra, unselected supports do not receive an unjustified
optimality inequality.

## The optimizing price

First divide population coordinate i by the positive full-equilibrium
abundance z_i, and divide growth row i by |a_ii| z_i. Thus the full equilibrium
is 1 and the diagonal is -1. These positive changes of units preserve growth
signs, resident equations and existence of a saturated mixture.

Assume such a mixture exists. Minimize 1ᵀG w subject to w ≥ 0, 1ᵀw = 1 and
G w ≤ 0. The feasible polytope is nonempty and compact. Linear-programming
duality supplies λ ≥ 0 and β with p = 1 + λ satisfying

\[
p^T G^S\ge\beta,\qquad
w_S(p^T G^S-\beta)=0,\qquad
\lambda_i(Gw)_i=0.
\]

For the sign convention, the Lagrangian is
β + Σ_S w_S(pᵀG^S − β). Equality of primal and dual values gives the displayed
complementarity conditions and β = 1ᵀG w ≤ 0. All positive-mass columns lie on
the hyperplane pᵀg = β. Carathéodory's theorem in this at-most-five-dimensional
hyperplane preserves the same growth mean with at most six columns. Retain
this reduced mixture and recompute all its population moments.

For occupied species j let d_j be its mean abundance in the normalized units;
for an unoccupied species put d_j = 1. Set X_j = y_j/d_j, and let H_i(X) be p_i
times normalized growth row i. Its diagonal magnitude is p_i d_i and its full
equilibrium coordinate is 1/d_i. Consequently its diagonal input there is
exactly p_i, at least one, and equal to one if its mean growth is negative.
The sum L(X) = Σ_i H_i(X) is β on every selected community and at least β on
every realized root community.

## Reweighting preserves the price

For occupied species j, E_w X_j = 1. The weights w_S X_j^S therefore form a
probability supported on the same selected communities. Affineness gives

\[
L(E_wX)=\beta,\qquad L(E_w[X_jX])=\beta,\qquad
H_j(E_w[X_jX])=0.
\]

The last equation follows because positive reweighted mass requires species j
to be resident. The coordinates of these reweighted means form one symmetric
matrix B_jk = E_w(X_j X_k). Its covariance on the occupied coordinates is
positive semidefinite:

\[
v^T Bv\ge\left(\sum_jv_j\right)^2.
\]

This is simply nonnegativity of the variance of Σ_j v_j X_j. If j is
unoccupied, the products involving X_j vanish and its conditional-price
equation is omitted. No division by a zero mean is used.

Every donor-column sum over a set I of receiving rows has the form c X_j,
where c = Σ_(i∈I) a'_ij is fixed across physical communities and all these
means. Its value at the positive full equilibrium determines whether c is
positive, negative, or zero. The same sign preserves, reverses, or collapses
all abundance comparisons. An individual positive interaction magnitude also
preserves comparisons of rational multiples and midpoint sums. These are
necessary identities; treating their images as separate variables relaxes
the original nonlinear equations.

## What the replay establishes

The query generator substitutes one variable for each input at each node and
enforces the shared equations, order comparisons, price identities and moment
inequalities. Every actual optimizing mixture gives an assignment satisfying
the formula. Therefore an `unsat` result excludes that mixture. A `sat` result
for this relaxation proves neither a counterexample nor failure of permanence.

The current six-pattern manifest contains 70 grouped root queries, 28
fixed-support column queries, 24 chart queries, 11 ratio queries and one
midpoint query: 134 arithmetic obligations. Each fixed-support exclusion is
checked before it is removed from the associated grouped formula. All other
selections of at most six supports remain in that formula. The root records
are regenerated from the graph, rather than accepted from a search transcript.

Z3 checks the full queries. Proof-checking cvc5 checks the same queries, except
that 42 obligations use archived subsets of their assertions. The verifier
checks the regenerated full-formula hash and every subset index. An inconsistent
subset implies that the original formula is inconsistent. The archived
subsets improve replay time; they introduce no additional hypotheses.

The controls require both solvers to admit the known attracting N1 example
in both query forms and to exclude a diagonal example. The generic identities
are formalized in [PricedMoments.lean](../../Maths/SixSpeciesClassification/PricedMoments.lean)
and its imported modules. Root enumeration, LP duality, the dynamical reduction,
and the 134 solver obligations are not an end-to-end Lean theorem.

From this directory, with the pinned solvers installed and AnchorScopes built
from its checked-in C# sources:

```sh
python check_priced_moments.py --z3 /path/to/z3 \
  --scope-command /path/to/AnchorScopes --workers 1 --seconds 100
```

The [workflow](../../.github/workflows/lotka-volterra-six.yml) records installation
and compilation commands. The [proof manifest](priced-moment-proofs.jsonl)
and [assertion selections](priced-moment-assertions.jsonl) contain every retained
certificate. Counts of newly settled sign classes are kept separate from
the much larger, overlapping labelled families obtained by sign variation
and edge deletion.
