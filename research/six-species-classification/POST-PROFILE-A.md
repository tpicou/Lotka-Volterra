# Positive-pair and distinct-five certificates

The following three sign classes have positive certificates from the positive-pair and distinct-five arguments.

| Canonical key | Interactions | Roots | Analytic applications | Arithmetic obligations |
|---|---:|---:|---:|---:|
| `1cd50aa20:c800a000` | 13 | 6 | 5 | 16 |
| `663d12160:63802000` | 14 | 12 | 12 | 12 |
| `763d12160:63802000` | 15 | 15 | 12 | 15 |

All **33 roots and 72 obligations** are covered. The 43 arithmetic
applications reduce to 39 distinct queries; their selected assertions are
independently refuted by Z3 and proof-checking cvc5. The other 29 obligations
are guarded applications of the written local proofs.

## The local arguments

The thirteen-interaction class adds a positive displayed coefficient
`B[2,1]=m` to the distinct five-community matrix. Set `d0=d+m`. The actual
source comparisons strengthen, and the C/D formulas equal the old formulas
at d0. Crucially, the actual B loss bounds the formal old loss through
`R R0 (B5_old-B5_actual)=ell*f*m*[1+h+gj+(d0+e)(i+fj)]>=0`.
Both denominators are positive. This supplies the old scalar coefficient
inequality without assuming that the formal old B community is physical.
The checker reconstructs 94 identities and replays 10,753 positive
coefficients; independent matrix reconstruction checks 50 identities.
[Written proof](continuation/distinct-m-2026-11-28/PROOF.md) ·
Independent review

The other two classes use the existing terminal60 theorem with m,p>0 and
n=0 or n>0. That theorem already allows nonnegative optional coefficients.
The new gate verifies the exact signs, permutation `(1,4,2,5,0,3)` and
physical resident guards. All 77 allowed local families are checked for
each key; 5,380 malformed controls are rejected. Fresh arithmetic coverage
also handles the sectors outside those local families.
Local application review ·
Complete coverage review

## Verification and classification

The central checker reconstructs every obligation and its selected assertions. Each of the three classes has 720 distinct labellings, and both modes of the classifier agree on all 2,160 matrices.

Central-consumer verification ·
Census delta audit ·
Full frontier checks ·
All relabellings

These three class proofs use the manuscript's boundary-component argument,
written local mathematics and exact computation. The [general Lean proof](verification-review.md) also gives the sign verdicts. Original-equilibrium normalization retains
the positive speed in each growth row; dividing a complete row inequality
by that speed does not assert a dynamical equivalence under row scaling.
The separate [Profile A theorem](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean) is fully proved in
Lean under its original sign and positive-equilibrium assumptions.
