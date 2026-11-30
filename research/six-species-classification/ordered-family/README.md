# Permanence with two optional losses into species 0

Lean proves qualitative permanence for all four choices of the interactions from species 4 and 5 into species 0. Both coefficients may independently be zero or strictly negative. For every realization with a strictly positive equilibrium, each strictly positive initial state has a unique global forward solution. Every such solution eventually stays in common positive lower and upper bounds for that realization. The entry point for a census-labelled matrix is `OrderedLossPermanence.canonical_end_to_end`. [Permanence theorem](../../../Maths/SixSpeciesClassification/OrderedLossPermanence.lean) · [Signs, principal minors and relabellings](../../../Maths/SixSpeciesClassification/OrderedLossFamily.lean)

Rows give receiving species and columns give source species, numbered from zero. With both optional interactions absent the rows are `-0-000/0-0+0-/00-00+/000-+0/+00---/0+-0+-`.

| 4 → 0 | 5 → 0 | Canonical support mask | Canonical negative mask |
| --- | --- | --- | --- |
| Absent | Absent | `5a84a1810` | `480421000` |
| Negative | Absent | `56a462420` | `62460000` |
| Absent | Negative | `5e84a1810` | `4c0421000` |
| Negative | Negative | `5ea462420` | `4c2422000` |

## Why the nine selections suffice

A boundary measure that could violate permanence would give every species nonpositive mean growth. Its positive masses select occupied faces. Each resident’s mean on its face satisfies that face’s equilibrium equation. The finite checks use comparisons of the resulting populations and growth rates, including zero growth. Lean proves that every retained clause holds for the actual equations with the two specified interaction signs. [General reduction from invariant measures](../../../Maths/SixSpeciesClassification/FiniteMixturePermanence.lean) · [Clause interpretation](../../../Maths/SixSpeciesClassification/FamilyOrderCertificate.lean)

| Certificate | Input clauses | LRAT proof steps | Consequence |
| --- | ---: | ---: | --- |
| Proper facets | 10,069 | 7,552 | Each nonempty candidate graph in a proper facet has a sink, as required by the resident-face induction. |
| Occupied faces | 6,970 | 10,521 | Every candidate for a saturated boundary measure satisfies one of nine selections and its associated growth inequalities. |

For any linear observation of the populations, if one occupied face lies strictly above its weighted mean then another lies strictly below it. For example, in the selection with masks 24, 26, 49, 50 and 52, species 2 occurs only on face 52. Its mean lies strictly between zero and its population on that face. The argument also uses observations combining several inputs to a growth equation. All observations use the same masses. For each of the nine selections these comparisons contradict the simultaneous nonpositive growth inequalities. [Nine selections](../../../Maths/SixSpeciesClassification/OrderedLossAtlas.lean) · [Common weighted mean](../../../Maths/SixSpeciesClassification/OrderedMixtureLaw.lean) · [Face equations](../../../Maths/SixSpeciesClassification/OrderedLossSelections.lean) · [Arithmetic contradictions](../../../Maths/SixSpeciesClassification/OrderedMixtureArithmetic.lean)

## Replay

From the repository root, run

```sh
lake build Maths.SixSpeciesClassification.OrderedLossPermanence
lake env leanchecker -v Maths.SixSpeciesClassification.OrderedLossFacetCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.OrderedLossPlacementCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.OrderedLossSelections
lake env leanchecker -v Maths.SixSpeciesClassification.OrderedLossPermanence
```

The build reads the committed clause witnesses and LRAT traces. To regenerate the two refutations with Python and CaDiCaL, run

```sh
python research/six-species-classification/ordered-family/check_orders.py --solver cadical --output ordered-family-replay
```

