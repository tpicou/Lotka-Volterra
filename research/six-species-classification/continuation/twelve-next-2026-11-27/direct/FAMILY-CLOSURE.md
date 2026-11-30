# A completely classified32-specialization template

The two verified support-mixture families share the same ten fixed reciprocal-tree arcs. Their optional entries are, in zero-based row/column notation,

| Coefficient | Entry | Sign |
|---|---|---|
| d | (2,0) | negative |
| e | (2,1) | positive |
| t | (1,5) | positive |
| ell | (0,5) | positive |
| m | (3,5) | negative |

Each optional coefficient is either zero or strictly positive. The first family permits d,e,ell,m with t=0; the row-five family permits d,t,ell,m with e=0. Each has16 exact canonical specializations, with8 in their intersection. Their union therefore contains24 classes. All24 are now covered by complete positive-class proofs:15 inherited public certificates and9 separately verified in this push. These counts include existing specializations and must not be presented as24 newly solved cases.

The other8 specializations have e,t>0. They contain the explicit all-positive cycle1→2→3→4→5→1, so the HKS necessary cycle condition rejects qualitative permanence. Thus the complete32-specialization template has the simple split:24 positive classes when e*t=0, and8 cycle violations when e,t>0. The negative verdict concerns qualitative permanence of the sign class; it does not assert failure for every numerical realization.

`family_closure.py` regenerates the exact union and canonical keys, verifies all9 current complete-case receipts and their source dependencies, checks inherited positive classifications and hashes their exact table rows, and verifies the positive cycle in each of the8 remaining patterns. `family-closure.json` contains every proof reference and `family-closure.tsv` is the compact32-row index. No public classification file is modified by this aggregation.

The row-five contribution consists of the new12-interaction66390 class, two13-interaction classes5639a8420 and5635a8420, and the14-interaction74e4f0408 class. Its four full-case replays cover62 fresh roots and242 obligations:180 analytic applications and62 independently checked arithmetic queries. The generic proof uses70 exact identities and the four checked Lean RowFiveCompensation lemmas. The five other new classes retain the independent nested-population transfer package.
