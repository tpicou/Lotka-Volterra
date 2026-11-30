# Guarded intermediate communities for four twelve-interaction patterns

The local removal and singleton-insertion arguments in
[FORCED-COMMUNITIES.md](FORCED-COMMUNITIES.md) apply whenever their specific
zero entries, interaction signs, feasible endpoints, and growth signs hold.
`generic_forced_communities.py` checks those conditions directly and repeats
the two rules to closure. The pattern must satisfy the cycle-admissibility
condition that supplies the nonsingular principal systems used in the
argument. Each newly inserted community is feasible and belongs to the same
strongly connected invasion-graph component as the endpoints. It therefore
inherits the optimizer's price lower bound.

This gives complete certificates for six additional canonical patterns:

```text
3668b0220:304080020
666892220:600090020
6a4851c08:600050c00
6e290a420:682008020
723862408:600060400
766908420:700100420
```

The formulas and root scopes are regenerated separately for every pattern.
No conclusion is transferred merely because one pattern contains another.
In particular, adding an interaction that violates a protected zero can
invalidate a forcing rule.

Each of the first four patterns has 17 fresh roots: 2 infeasible roots and 15 retained
grouped mixture queries. Its 52 obligations comprise 2 feasibility queries,
15 grouped queries, 29 ordinary chart cuts, and 6 column-moment cuts with
forced communities. The fifth pattern has 15 roots and 33 obligations:
15 grouped queries, 10 chart cuts, 7 forced column cuts and one ordinary
column cut. The sixth has 19 roots and 54 obligations: 19 grouped queries,
27 chart cuts and 8 forced column cuts. Neither of the last two omits a
root. All 347 obligations in the combined `forced-communities.tsv` package
are arithmetic obligations. It contains these six patterns and the original
eleven-interaction pattern; the original five manifests and 260 assertion
receipts are preserved unchanged.

`check_generic_forcing.py` tests protected zeros, sign and input guards,
all 720 species relabelings, a positive exact-rational example, and exact
component membership for the existing N1 negative control. These are
additional implementation controls; the general rule follows from the
local equilibrium and graph arguments.

Run the complete package with an importable cvc5 Python package:

```text
python -O check_forced_communities.py --z3 Z3_EXECUTABLE --scope-command ANCHOR_SCOPES_EXECUTABLE --seconds 120
```

The checker regenerates complete root coverage and all formulas, then
requires Z3 and proof-checking cvc5 to return UNSAT on the same hash-bound
subsets of original assertions. It also replays all three priced-mixture
controls. This is an exact computational certificate using analytic
forcing lemmas; it is not an end-to-end Lean formalization. No rank cut or
numerical approximation is used in these new certificates.
