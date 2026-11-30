# Permanence for the eight averaged sign patterns

Each of the interactions from species 4 to 0, 2 to 1, and 2 to 5 may have any nonnegative strength. The other entries have the signs of the averaged base matrix. For every such realization admitting a strictly positive equilibrium, every positive initial state has a unique global forward solution. All six populations eventually stay within positive lower and finite upper bounds common to that realization. The theorem applies in both the displayed species order and the canonical census order. [Family theorem and canonical bindings](../../../Maths/SixSpeciesClassification/AveragedFamilyPermanence.lean)

| Active optional entries (recipient, source) | Canonical census key |
| --- | --- |
| None | `4e4509620:440500400` |
| (0,4) | `563909a10:21900800` |
| (1,2) | `2c7c18320:240018200` |
| (0,4), (1,2) | `6631e8910:21028800` |
| (5,2) | `2e5c18320:240018200` |
| (0,4), (5,2) | `4e9958520:440018400` |
| (1,2), (5,2) | `5cbc28310:9028200` |
| All three | `5cbc68310:9028200` |

## Why one set of checks covers the family

Positive principal minors determine a unique formal equilibrium on every face. Let $x_s,x_t$ be two such equilibria and $g_s,g_t$ their per-capita growth vectors. Subtracting the two equations for species $i$ cancels its intrinsic growth term.

$$
g_{s,i}-g_{t,i}=\sum_j B_{ij}(x_{s,j}-x_{t,j}).
$$

The same coefficient multiplies a population difference at every pair of faces. A positive coefficient preserves the order, a negative coefficient reverses it, and a zero coefficient makes that term vanish. Each optional entry has a single presence flag shared across all comparisons. Lean proves these facts for the actual coefficients and checks the ordering of real numbers across triples of faces. Comparisons also apply to formal equilibria with negative populations. Only physical faces can carry measure. [Order identities](../../../Maths/SixSpeciesClassification/AveragedFamilyOrders.lean) · [Interpretation of the finite rules](../../../Maths/SixSpeciesClassification/AveragedFamilyClauses.lean)

| Checked contradiction | Retained input clauses | LRAT steps |
| --- | ---: | ---: |
| A boundary graph with a successor at every vertex omits a species everywhere | 7,947 | 7,365 |
| A physical proper face has a compensated selection of strict subfaces in its resident coordinates | 6,141 | 4,765 |
| A compensated selection on a two-sided boundary graph lies outside all 77 ordinary rows | 8,296 | 14,140 |

A saturated measure has nonpositive mean growth in every species. If a species gains on one occupied face, it must lose on another. The first two checks and recurrence place the occupied faces on the boundary graph. The third check puts them in one of 77 selections. In each selection, the source and terminal population inequalities give strictly positive mean growth for some species at the measure’s actual weights. This contradiction excludes saturation and proves permanence. [Measure and recurrence](../../../Maths/SixSpeciesClassification/Averaged4eMeasure.lean) · [Weighted growth exclusion](../../../Maths/SixSpeciesClassification/BulkAveraged4eExclusion.lean) · [Independent zero-input proof](../averaged-base/)

## Reproduce the result

From the repository root, build the theorem and replay the certificate consumers and the final theorem in Lean’s kernel.

```sh
lake build Maths.SixSpeciesClassification.AveragedFamilyPermanence
lake env leanchecker -v Maths.SixSpeciesClassification.AveragedFamilyFacetCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.AveragedFamilySubfacesCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.AveragedFamilyPlacementCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.AveragedFamilyPermanence
```

To regenerate the three certificates, run the following with Python 3.9 or later and CaDiCaL on the path. The committed files include the trimmed inputs, a witness for every input rule and the LRAT derivations. [Generator](check_orders.py) · [Certificate files](certificates/)

```sh
python research/six-species-classification/averaged-family/check_orders.py --solver cadical --output averaged-family-replay
```
