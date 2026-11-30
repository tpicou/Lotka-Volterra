# Three further five-support exclusions

All three requested twelve-interaction classes are settled by exact five-support inequalities and complete regenerated root coverage.

| Canonical class | Main comparison | Roots | Obligations | Analytic / arithmetic |
|---|---|---:|---:|---:|
| `34e8b0220:304080020` | Ratio bound followed by a concave quadratic on the physical resident interval | 17 | 82 | 10 / 72 |
| `36c8b0220:304080020` | Explicit zero-input reference inequality and improved growth/ratio bounds | 9 | 15 | 1 / 14 |
| `6a1918a10:601008a00` | Two algebraic comparisons with proved domains and strict margins | 9 | 15 | 4 / 11 |

The total is **35 roots and 112 obligations**, including fifteen guarded analytic exclusions and 97 arithmetic refutations. The public twelve-interaction package now has eight classes, 89 roots and 248 obligations. The original five manifests and 136 receipts are preserved.

The first case includes the weak-growth equality boundary. Its ratio numerator remains strictly positive through the physical resident numerator, even when the weak guard is zero. It does not assume a positive threshold coefficient: an exact counterexample to that tempting shortcut is retained in the evidence archive. This counterexample invalidates only the shortcut, not permanence.

Fixed-matrix cone compression reduced the 35 or 36 raw growth/feasibility inequalities to seven or eight generators, with exact nonnegative rational reconstructions. This was a discovery aid. The class proofs hold for the complete coefficient domains specified in their written arguments; fixed-matrix cone computations alone do not establish those universal statements.

## Verification and scope

The three integer-polynomial certificates verify 55, 62 and 66 identities. All **183 identities** also pass an independent SymPy backend; direct resident-matrix inversions separately check the supplied equations. Strict applicability guards require the exact canonical key, selected supports, positive residents, four strict invasion signs and one weak invasion sign. The public integration audit regenerates all 112 new obligations and rejects 144 malformed or inapplicable fixtures.

Every arithmetic refutation is replayed with Z3 and independently proof-checking cvc5 on hash-bound regenerated assertions. Fresh enumeration covers all 35 roots, including roots discharged by feasibility. Numerical searches, SAT relaxations and conditional discovery runs contribute no verdict.

Lean's [FiveRowInterval](../../Maths/SixSpeciesClassification/FiveRowInterval.lean) proves four reusable compression, reconstruction and interval lemmas. The existing [FiveSupportReduction](../../Maths/SixSpeciesClassification/FiveSupportReduction.lean) and [IntervalQuadratics](../../Maths/SixSpeciesClassification/IntervalQuadratics.lean) supply the common algebraic implications. The case-specific sign arguments are written proofs supported by exact checks. These results do not constitute an end-to-end Lean formalization of the dynamical permanence bridge or the full classification.

## Derivations and replay

- [First case](continuation/five-support-2026-11-27/case34/CASE34-PROOF.md), [second case](continuation/five-support-2026-11-27/case34/CASE36-PROOF.md), and [third case](continuation/five-support-2026-11-27/case6a/PROOF.md).
- [Combined manuscript appendix](proofs/row-five-comparisons.typ).
- Independent review and public archive audit.
- [Supplementary proof and certificate methods](supplement/supplement.pdf).

```sh
python -B -O check_eleven_mixtures.py --package twelve --z3 Z3_EXECUTABLE --scope-command ANCHOR_SCOPES_EXECUTABLE --seconds 120
```

The three verifiers `row_five_34.py`, `row_five_36.py` and `row_five_6a.py` are loaded by the public applicability guard; each runs its exact identities before its exclusion can be used.
