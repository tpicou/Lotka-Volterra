# Permanence of the distinct family

All sixteen sign patterns in this six-species family are qualitatively permanent. For any realization with a strictly positive equilibrium, the original Lotka–Volterra equations have a unique global forward solution from each strictly positive initial state. Every such solution eventually stays bounded above and away from zero in every coordinate, with common bounds for the realization. Lean proves the statement for the displayed matrix and for each canonical census key. [End-to-end theorem](../../../Maths/SixSpeciesClassification/DistinctPermanence.lean) · [Census keys and permutations](../../../Maths/SixSpeciesClassification/DistinctCensus.lean)

Rows give receiving species and columns give source species, both numbered from zero. The optional coefficients below vary independently over the nonnegative reals. Zero removes the interaction and a positive value enables it. [Matrix and parameter signs](../../../Maths/SixSpeciesClassification/BulkDistinctDefinitions.lean) · [Normalization of a realization](../../../Maths/SixSpeciesClassification/DistinctRealization.lean)

| Bit in the census table | Coefficient | Interaction |
| ---: | --- | --- |
| 0 | `m` | 1 → 2 |
| 1 | `n` | 4 → 0 |
| 2 | `t` | 3 → 0 |
| 3 | `p` | 1 → 5 |

## Why the finite checks suffice

Positive principal minors give a unique formal equilibrium on each face. Subtracting the growth equations at two such equilibria cancels the intrinsic rate and compares population differences with growth differences. Every comparison uses the same four switches. Lean checks the interpretation of each retained clause in the original system and replays both propositional refutations. [Principal minors](../../../Maths/SixSpeciesClassification/DistinctPrincipal.lean) · [Finite rules](../../../Maths/SixSpeciesClassification/DistinctClauses.lean)

| Checked contradiction | Retained input clauses | LRAT steps |
| --- | ---: | ---: |
| A nonempty physical graph in a proper facet has an outgoing edge at every vertex | 8,231 | 8,081 |
| A compensated selection in a two-sided boundary graph misses all 54 guarded selections | 7,101 | 11,372 |

On a physical proper face, each boundary chain lies in a smaller resident core. The corresponding invariant mean equals the smaller face’s formal equilibrium. Positivity of the outer equilibrium and its principal minors then give a resident of the outer face with positive invasion rate. Induction on the number of resident species constructs the compact attractors needed for the full boundary graph. This also covers the five-species face omitting species 1 when the interaction from 4 to 0 is present. [Resident-face induction](../../../Maths/SixSpeciesClassification/ResidentFacetInduction.lean)

The placement certificate gives three selections covered by the original cycle inequality and 51 further selections. Face numbers are bit masks, with bit $i$ marking species $i$. On faces 26 and 27, every population except species 0 agrees. The growth combination $g_0+g_5/k$ cancels population 0, so the proof can add the two actual masses in that row. On occupied faces 29, 54 and 58, all growth rates are nonnegative. Removing their contributions preserves each nonpositive inequality assumed under saturation. The inequalities for the remaining source and terminal populations contradict saturation. Consequently every invariant probability carried by a full-system boundary chain gives some species strictly positive mean growth. [Boundary placement](../../../Maths/SixSpeciesClassification/DistinctReduction.lean) · [Pooled growth inequalities](../../../Maths/SixSpeciesClassification/DistinctPooledFaces.lean) · [Original invariant-measure weights](../../../Maths/SixSpeciesClassification/DistinctPooledMeasure.lean)

## Reproduce the proof

From the repository root with the pinned Lean toolchain and dependencies, run

```sh
lake build Maths.SixSpeciesClassification.DistinctPermanence
lake env leanchecker -v Maths.SixSpeciesClassification.DistinctFacetCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.DistinctPlacementCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.ResidentFacetInduction
lake env leanchecker -v Maths.SixSpeciesClassification.DistinctPermanence
```

The committed certificates include the input clauses, their rule witnesses and the LRAT traces. To regenerate them with Python and CaDiCaL, run

```sh
python research/six-species-classification/distinct-family/check_orders.py --solver cadical --output distinct-family-replay
```
