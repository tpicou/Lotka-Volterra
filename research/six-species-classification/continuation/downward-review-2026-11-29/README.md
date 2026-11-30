# Boundary exclusions when an interaction vanishes

Eleven sign classes use the following terminal and coupled population comparisons under the hypotheses of the six-species theorem.

| Deleted coefficient in proof coordinates | Canonical support and negative masks | Live roots | Local exclusions |
|---|---|---:|---:|
| Terminal60, k=0 | `2ecc22148:2c8002000`, `6a5509a20:25100800`, `723d12160:23802000` | 22 | 24 |
| Two-gap, c=0, t>0 | `6ac158a08:68c008008`, `789528c10:780408010`, `7ac158a08:78c008008` | 12 | 21 |
| Two-gap, j=0, t>0 | `4ec158a08:48c008008`, `3c9528c10:380408010`, `5ec158a08:58c008008` | 12 | 24 |
| Two-gap, j=t=0 | `7631a8210:321008200`, `5ed198220:54c008200` | 10 | 14 |

In the terminal60 family the difference in species-4 abundance between faces 57
and 60 stays strictly positive at k=0. This gives the comparison for an actual
weighted average containing face 60. In the two-gap family a weak inequality
suffices when c vanishes, and a separate positive summand keeps the comparison
strict when j vanishes. The gate requires positive species-2 growth at face 41
whenever that face is selected. Both gates bind the entire signed matrix,
the permutation of species and the positivity of every selected resident.
[Terminal population proof](terminal/PROOF.md) · [Two-gap population proof](coupled/PROOF.md)

Across 56 rooted branches, the finite rules exclude 1,853 selections. The population inequalities exclude the remaining 83. The [nested-mixture manifests](../../nested-mixture-proofs.jsonl) identify the corresponding cuts.

## Reproduction

From the classification directory, compile the scanner [as described in the reader-guide replay](../../ORDERED-MIXTURES.md#replay-the-reader-guide-class). With the cvc5 Python package installed, run

~~~sh
python -O check_eleven_mixtures.py --package nested --z3 PATH_TO_Z3 --scope-command PATH_TO_ANCHORSCOPES
~~~

For a Mono executable, pass `--scope-command mono PATH_TO_ANCHORSCOPES`.
