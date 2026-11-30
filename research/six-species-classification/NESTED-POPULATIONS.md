# Nested sources and population compensation

The community-compression theorem covers five additional higher-density classes and all sixteen optional-zero specializations of its matrix. A complementary row-five theorem gives the 24-class union and the 32-specialization cycle rule. [Community compression](COMMUNITY-COMPRESSION.md)

Four twelve-interaction classes are settled by one shared inequality theorem and complete regenerated root coverage.

| Canonical class | Optional coefficients set to zero | Roots | Obligations | Analytic / arithmetic |
|---|---|---:|---:|---:|
| `662918460:62808000` | d, m | 10 | 17 | 6 / 11 |
| `6a3918810:a3808000` | e, m | 10 | 31 | 17 / 14 |
| `6a3928810:a3828000` | e, ell | 11 | 32 | 15 / 17 |
| `6a6852808:a6800008` | ell, m | 10 | 31 | 18 / 13 |

The four certificates cover **41 fresh roots and 111 obligations**: 56 guarded analytic exclusions and 55 arithmetic refutations. The full twelve-interaction package now contains twelve classes, 130 roots and 359 obligations. Its preceding eight manifests and 248 receipts are preserved.

## One local theorem

In the displayed coordinates of the [proof](continuation/twelve-final-2026-11-27/nested/NESTED-PROOF.md), the source supports are drawn from 3, 7 and 11, the middle supports are 13 and 28, and the terminal supports are 56 and 58. There are seventeen allowed families with at most six supports. Physical support 11 cannot coexist in a saturated mixture with source 3 or 7. Each remaining source block has the same strict loss-to-gain bound. A population difference between the middle and terminal faces supplies a positive compensation term, producing the contradiction.

The theorem allows four coefficients to vanish independently. It includes both terminal endpoints and their positive mixtures, without assuming a strict invasion-sign guard or that adding an interaction preserves permanence. Its exact applicability guard requires the canonical key and support family, positive resident facts and consistent sign records. The positive full equilibrium is a premise of the surrounding classification framework.

## Verification and scope

The integer-polynomial certificate checks **67 identities**: seven positive principal determinants, all 42 face equations, and eighteen reduction identities. Independent symbolic and direct-matrix audits agree. Guard tests accept 136 valid minimal records, reject 4,924 malformed or inapplicable records, and match 84 family/root combinations in the fresh exports. These fixture counts are validation tests, not additional mathematical classes.

Every arithmetic obligation is reconstructed from fresh roots and replayed with Z3 and independently proof-checking cvc5. The combined twelve-class package passes all 359 obligations. Conditional discovery runs and numerical experiments supply no verdict.

Lean's [PopulationCompensation](../../Maths/SixSpeciesClassification/PopulationCompensation.lean) proves five generic steps: coefficient compensation, population compensation, strict-gap positivity, source compression and the weighted-row contradiction. The new module passed compilation, fresh kernel replay, an integrated root build and a transitive standard-axiom audit. The face formulas and case-specific sign deductions remain written proofs supported by exact arithmetic; no end-to-end Lean formalization of the dynamical permanence bridge or full classification is claimed.

## Evidence and replay

- [Complete local proof](continuation/twelve-final-2026-11-27/nested/NESTED-PROOF.md) and [manuscript appendix](proofs/nested-populations.typ).
- [Exact polynomial verifier](nested_population.py), strict guard audit, and Lean verification.
- [Supplementary proof and certificate methods](supplement/supplement.pdf) and census/frontier validation.

```sh
python -B -O check_eleven_mixtures.py --package twelve --z3 Z3_EXECUTABLE --scope-command ANCHOR_SCOPES_EXECUTABLE --seconds 120
```
