# Community compression and optional interactions

The community-compression and optional-interaction arguments certify eleven classes. Three have twelve interactions, six have thirteen, and two have fourteen.

| Canonical key | Interactions | Fresh roots | Obligations |
|---|---:|---:|---:|
| `346c18460:240018400` | 12 | 6 | 21 |
| `464198a30:20190020` | 12 | 4 | 13 |
| `66390a420:63808000` | 12 | 12 | 57 |
| `36c8b0260:648a0000` | 13 | 10 | 17 |
| `5635a8420:63120000` | 13 | 18 | 63 |
| `5639a8420:63920000` | 13 | 12 | 57 |
| `5a3d28810:a3920000` | 13 | 12 | 33 |
| `663918460:63808000` | 13 | 10 | 31 |
| `663928460:63828000` | 13 | 11 | 32 |
| `563d28460:63920000` | 14 | 12 | 33 |
| `74e4f0408:5024d0000` | 14 | 20 | 65 |

The eleven new certificates cover **127 fresh roots and 422 obligations**: 283 guarded analytic applications, 137 arithmetic refutations and two exact finite sign exclusions. Every arithmetic query passes Z3 and independently proof-checking cvc5. The final public twelve-interaction package contains 15 classes, 152 roots and 450 obligations; the new higher-density package contains eight classes, 105 roots and 331 obligations.

## Reused population comparisons

Five higher-density cases use the preceding [nested-population theorem](NESTED-POPULATIONS.md) unchanged. The new row-five comparison closes four further cases by proving a strict product inequality from the actual resident population differences, then eliminating the source and terminal weights. It allows four coefficients to vanish independently. Complete row-five proof · Independent exact audit · [Manuscript appendix](proofs/row-five-compensation.typ)

These two sixteen-specialization families overlap in eight classes. Their union covers 24 classes, including fifteen previously settled and nine new here. Among all 32 choices of the five optional interactions, the remaining eight contain an explicit all-positive five-cycle. In the displayed fixed-sign template the complete rule is therefore **e·t = 0**. This is a family theorem, not 24 additional census closures. [Exact family statement](continuation/twelve-next-2026-11-27/direct/FAMILY-CLOSURE.md) · All 32 bindings and proof references

## Two more twelve-interaction cases

For `464198a30:20190020`, two separate growth rows constrain the fractions in a nested source pair and a nested terminal pair. An affine terminal comparison and an exact positive source-endpoint polynomial compose to exclude every required four-, five- and six-community family. The endpoint expansion has 3,100,926 positive integer coefficients, independently reproduced with a separate integer engine. A shared second-root exclusion also applied locally to two classes still open at that stage. Those partial results did not enter the census. Both-pair proof · Shared second-root proof · Independent compression audit · [Manuscript appendix](proofs/correlated-rectangles.typ)

For `346c18460:240018400`, retaining the fifth loss inequality forces a strict bound on the coefficient region. The resulting affine gap is positive in three exhaustive parameter regimes. All 10,753 coefficients agree with an independent symbolic expansion, including the two weak boundaries. [Complete proof](continuation/twelve-next-2026-11-27/distinct/PROOF.md) · Independent audit · [Manuscript appendix](proofs/distinct-five.typ)

## Verification boundary and replay

The earlier audit below concerns these local lemmas. See the [Lean proof map](verification-review.md) for the general sign criterion.

Four generic Lean lemmas formalize the row-five product and weight-elimination steps. Compilation, fresh kernel replay, the integrated root build and the transitive standard-axiom audit pass. The audit covers 2,594 declarations, including 1,829 theorems; dependencies use the pinned prior build cache. Concrete face formulas, case-specific sign deductions, exact guard applicability and the dynamical permanence bridge retain their separate written/exact verification.

```sh
python -B -O check_eleven_mixtures.py --package twelve --z3 Z3_EXECUTABLE --scope-command ANCHOR_SCOPES_EXECUTABLE --seconds 120
python -B -O check_eleven_mixtures.py --package nested --z3 Z3_EXECUTABLE --scope-command ANCHOR_SCOPES_EXECUTABLE --seconds 120
```

Lean receipt · Census and frontier validation
