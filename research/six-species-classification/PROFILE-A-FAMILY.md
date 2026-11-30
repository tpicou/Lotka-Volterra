# Three optional-input extensions of Profile A

The displayed entries B02 = u and B15 = v are independently positive or zero, with B54 = 0. The twelve base magnitudes are positive. The following three choices have a positive optional interaction.

| Terms | Canonical class | Arcs | Fresh roots | Analytic applications | Arithmetic queries |
|---|---|---:|---:|---:|---:|
| u>0,v=0 | `1e9530a20:140500800` | 13 | 4 | 9 | 4 |
| u=0,v>0 | `4e5509a20:440500800` | 13 | 4 | 9 | 4 |
| u>0,v>0 | `2e5c58920:240018800` | 14 | 4 | 9 | 4 |
| Total | | | 12 | 27 | 12 |

## Local theorem and exact coverage

The local theorem excludes a componentwise nonpositive average of actual physical equilibria selected from source faces 7/15/23, both fixed faces 27/57 and terminal faces 44/45/46. Each source and terminal block is nonempty. There are 49 allowed selections per class, with positive masses on selected faces; unselected faces need no physicality assumption. The coefficient expression theta=clh−u is derived strictly positive from physicality and hypothetical saturation. It is not an extra parameter restriction or invasion-sign guard.

The exact audit checks 117 literal identities, including all resident equations and selected determinants; the independent reconstruction checks 58 identities. The independently reviewed strict gate binds all 36 matrix entries, each unique canonical permutation, the zero/nonzero optional pattern and every selected resident sign. Its independent controls accept 147 minimal applications and reject 6,473 malformed ones. A separate coverage control suite rejects 5,100 malformed cases.

[Written u/v proof](continuation/profile-a-family-2026-11-28/algebra/PROOF-UV.md) · [Preserved u-only derivation](continuation/profile-a-family-2026-11-28/algebra/PROOF.md) · [Exact audit](continuation/profile-a-family-2026-11-28/algebra/uv-verification.json) · Independent gate review

Fresh complete root enumeration and exhaustive selected-subset coverage give 39 obligations: 27 guarded analytic applications and 12 distinct grouped arithmetic queries. Each exact assertion subset is independently refuted by Z3 and cvc5 with proof checking enabled. The proof does not transfer base Profile A root coverage to the new signs. Actual parent/child solver module paths, source hashes and runtime inventories are checked before and after replay; failed or unknown exploratory outcomes are preserved.

[Supplementary proof and certificate methods](supplement/supplement.pdf) · Independent complete-replay review · Central-consumer reconstruction

## Lean scope and census checks

`ProfileAUVExclusion` proves the local comparison. `ProfileAUVMatrix` derives its premises from the normalized matrix, physical faces and the six saturated growth rows. The Lean theorem `ProfileAFamily.qualitatively_permanent` proves qualitative permanence for all eight choices of the three optional arcs. It assumes the original sign pattern and the existence of a strictly positive equilibrium. For the seven nonempty choices Lean proves placement of every relevant saturated boundary measure in the recorded roots. [Family theorem](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean) · [Boundary coverage and replay](continuation/profile-a-uvw-localization-2026-11-29/README.md)

Local comparison receipt · Literal matrix receipt

Normalization at a positive equilibrium retains a positive speed in each row of the population equations. Dividing the entire mean-growth inequality by that speed preserves its sign; independent row scaling is not asserted to give a common dynamical time change.

Both classifier modes agree on all 720 relabellings of each of the three classes.

Census delta · Full frontier checks · All relabellings · Independent execution review

## All seven optional relatives are settled

The negative optional interaction requires the [w-only proof](PROFILE-A-W.md) or the [combined-input inequalities](PROFILE-A-UVW.md).
