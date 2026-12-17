# Exact twelve-interaction mixture certificates

The current package contains **18 classes, 170 roots and 495 obligations**. The [latest proofs](PHYSICAL-ENDPOINTS.md) add 3 twelve-interaction classes. All preceding fifteen manifests and 450 receipts are preserved. The higher-density package now contains 10 classes, 119 roots and 363 obligations, preserving its previous eight manifests and 331 receipts. Earlier stages retain their historical counts below.

The five-support argument in [FIVE-SUPPORTS.md](FIVE-SUPPORTS.md) extends to
three further signed classes. Each extension checks the actual changed
equations and its physical-face and invasion-sign hypotheses. No claim of
monotonicity under adding an interaction is used.

| Canonical class | Main argument | Fresh roots | Obligations |
|---|---|---:|---:|
| `66a928420:602008020` | Positive input from species 3 to species 6; smaller negative threshold and slope terms | 9 | 21 |
| `6e2918420:682008020` | Shifted input and coefficient threshold; incompatible physical faces 30 and 49 | 17 | 42 |
| `7298a8210:601028200` | Negative input from species 1 to species 4; positive improvements in both coefficient comparisons | 9 | 21 |

Species labels in the table are the earlier five-support proof coordinates.
The last class is relabelled by the old-to-canonical permutation
`(2,0,1,3,4,5)` in zero-based indices. Exact guards enforce the canonical key,
selected supports, physical resident positivity and four strict and one weak
invasion signs. The root contradiction additionally requires both faces to
be physically present; it cannot insert a missing face to omit a root.

The original three-case package has **35 roots and 84 obligations**: **48 arithmetic
refutations, 32 analytic exclusions and four finite sign exclusions**.
Five of the analytic exclusions rule out entire roots. All other selectors
are covered by regenerated grouped-mixture queries.

The public replay passed under optimized Python with a freshly compiled
root enumerator, Z3, independently proof-checking cvc5 and all three controls.
Every arithmetic assertion subset is bound to its regenerated full formula
by SHA-256. SAT relaxations and numerical searches contribute no verdict.

```
python -O check_eleven_mixtures.py --package twelve --z3 Z3_EXECUTABLE --scope-command ANCHOR_SCOPES_EXECUTABLE --seconds 120
```

The original eleven and extended packages also regenerate their original
formula hashes after the shared-checker update. No old mathematical query
changed. Independent audits checked public promotion, complete coverage and
malformed archives. A separate SymPy implementation inverted the actual
resident matrices and verified 243 identities, including the changed face
equations and coefficient-threshold comparisons.

Lean's [FiveSupportReduction](../../Maths/SixSpeciesClassification/FiveSupportReduction.lean)
checks the common weight elimination and physical-face inequality
contradiction. The new module compiled and passed its own kernel replay;
the integrated project import and transitive axiom audit passed. The
pattern-specific algebra and positivity arguments remain written proofs
backed by exact polynomial checks. See the [Lean proof map](verification-review.md) for the general sign criterion.

Complete derivations and evidence:

- Positive 3-to-6 input.
- Shifted-input five-support proof
  and physical-face incompatibility.
- Negative 1-to-4 input.
- Public replay,
  independent symbolic audit,
  public archive audit,
  and Lean verification.
