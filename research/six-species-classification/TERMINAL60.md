# Terminal60 class certificates

These two certificates concern one thirteen-interaction and one fourteen-interaction class with the optional coefficient $p=0$. The positive-pair cases are treated separately. [Positive-pair certificates](POST-PROFILE-A.md)

| Canonical key | Interactions | Fresh roots | Analytic applications | Arithmetic queries |
|---|---:|---:|---:|---:|
| `4e5509a20:65100800` | 13 | 6 | 12 | 6 |
| `6e5509a20:65100800` | 14 | 6 | 12 | 6 |

All **12 roots and 36 obligations** are covered. The 12 arithmetic queries
are independently refuted by Z3 and proof-checking cvc5; the other 24
obligations apply the guarded local theorem. Each root has one grouped
exhaustion query, covering selections that omit a required local block.
The analytic application counts per root are 1, 2, 1, 2, 4 and 2 for each key.

## The new local comparison

The sources are displayed faces 7, 15 and 23; the fixed faces are 27 and 57;
the terminal alternatives are 44, 46 and 60. Every occupied resident and
every selected mixture weight is positive. This gives 49 local families,
including 28 new families containing 60. Combined with the earlier
44/45/46 theorem, the gate accepts 77 families for each of these two keys.

The first product retains the actual population difference
`x4(57) - x4(C)`, which remains positive when C contains face60. The second
product uses the face27 loss to derive `e + f > 1`. The proof obtains
`c > 1` from the weighted row inequalities only after proving the needed
terminal gain positive. These signs make the exact remainder for `q46 - R`
positive, including the formerly untreated branch `R > ce`.

The theorem includes nonnegative optional coefficients. The new gate is
restricted to `m > 0`, `p = 0`, with `n = 0` or `n > 0`. Its exact species
permutation is `(2,4,3,5,0,1)`: displayed terminal60 is canonical43, while
canonical60 is displayed source15. Mixed displayed45/60 selections are
not accepted by this rule.

[Manuscript proof](proofs/terminal60.typ)
· [Frozen local proof](continuation/faces-2026-11-28/extra60-closure/EXTRA60-PROOF.md)
· [Exact gate](continuation/faces-2026-11-28/extra60-closure/extra60_extension.py)

## Verification and scope

Independent checks reconstruct 117 exact identities, 34 resident-numerator
identities and the positive determinants of all nine selected faces.
Strict resident sign guards therefore describe actual physical face
coordinates. The gate accepts 154 minimal valid records and rejects 5,376
malformed controls. Both complete root sets are regenerated, and all
remaining grouped arithmetic obligations receive independent solver receipts.

Original-equilibrium normalization retains the positive speed of each
growth row. Dividing a complete weighted row by that speed preserves its
inequality; independent row scaling is not asserted to preserve trajectories.
This method uses the manuscript's boundary-component argument and
the exact finite certificates. Lean verifies conditional scalar compositions
in `AveragedTerminal60`. The [collective proof](../../Maths/SixSpeciesClassification/Hybrid/Combined680.lean) covers the 680 certificate classes.

Independent mathematical and guard review
· Thirteen-interaction replay
· Fourteen-interaction replay

The two classes account for 1,440 labelled matrices.

Census audit
· Frontier checks
· [Current unresolved list](unresolved-6.tsv)

## Positive terminal inputs

The two p>0 averaged-input profiles now have complete fresh coverage and
independent dual-solver replay. Their community41 and densest-profile
sectors were exhausted by the exact arithmetic queries; no unguarded
replacement of a physical41 face by57 was used. Mixed45/60 selections
remain outside the local analytic rule and receive only the conclusions
justified by their separate arithmetic coverage.

Profile A also has its separate completed end-to-end Lean proof.
[New class certificates](POST-PROFILE-A.md) · [Profile A theorem](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean)
