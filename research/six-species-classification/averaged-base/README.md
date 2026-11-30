# The averaged class with zero optional inputs

Lean proves qualitative permanence for the canonical sign pattern `4e4509620:440500400`. For every real realization with these signs and a strictly positive equilibrium, every positive initial state has a unique global forward solution. Each such solution eventually has all six populations bounded above and bounded away from zero by constants common to that realization. The independent census certificate checks eight boundary root records, twelve analytic applications and eight grouped arithmetic refutations. [Permanence and global solutions](../../../Maths/SixSpeciesClassification/Averaged4ePermanence.lean) · Census certificate

## Which communities can carry mass?

Species are numbered 0 to 5. A support mask is the sum of `2^i` over its resident species. A saturated boundary measure has nonpositive mean growth in every species. The finite search records which supports have positive mass and which missing species can gain or lose there.

| Refutation | Possibility ruled out | Input clauses used | LRAT steps |
| --- | --- | ---: | ---: |
| Facet | A nonempty graph of feasible boundary supports has a successor at every vertex and omits one species everywhere. | 10,717 | 4,602 |
| Subfaces | A physical outer support can be saturated in all its resident coordinates by a compensated selection of its proper subfaces. | 4,874 | 477 |
| Placement | A compensated selection on a two-sided boundary graph lies outside every row described below. | 8,821 | 4,681 |

In 77 selections, faces 43 and 58 carry positive mass. The source is a nonempty subset of either `{37,39,45}` or `{37,39,53}`, and the terminal is a nonempty subset of `{28,29,60}`. Lean proves that these occupied cells give positive mean growth in some species for the original invariant probability. The two source lists overlap, so selections shared by both are counted once. [Original-coordinate proof](../../../Maths/SixSpeciesClassification/Averaged4eRealization.lean) · [Invariant-measure proof](../../../Maths/SixSpeciesClassification/Averaged4eBoundary.lean)

The other three selections have supports `{53,54,60}`, `{28,53,54}`, or `{28,29,53,54}`. The finite check gives nonpositive growth of species 3 at face 53, species 0 at face 54, and species 1 at the terminal (60 or 28). On faces 28 and 29 the populations of both 1 and 5 vanish, so species 1 has the same growth at both. The resident equations now force species 5 to have strictly positive growth at each occupied terminal. It has zero growth at the two sources, where it is resident. Positive terminal mass therefore contradicts saturation. [Residual growth inequality](../../../Maths/SixSpeciesClassification/Averaged4eResidual.lean) · [Exclusion of all three selections](../../../Maths/SixSpeciesClassification/Averaged4eRowExclusion.lean)

## From invariant measures to the finite checks

Positive principal minors give a unique formal equilibrium on each face. On any cell with positive mass, the resident mean satisfies its face equations, so its invasion rates equal the original growth rates at that equilibrium. If one occupied support gives a species positive growth, saturation requires another occupied support on which that species has negative growth. Recurrence puts these supports in the resident cores of the same boundary chain. A single core is excluded by invasion from a missing species. In the other case, each occupied support belongs to a graph with both incoming and outgoing connections. [Principal minors](../../../Maths/SixSpeciesClassification/Averaged4ePrincipal.lean) · [Invariant measures and recurrent supports](../../../Maths/SixSpeciesClassification/Averaged4eMeasure.lean)

Lean verifies the signs of the determinant coefficients in every basis-exchange row. For each retained input clause, it checks the encoded rule and proves the clause under the corresponding facet, subface or placement scenario. The three LRAT proofs then give proper-face persistence, the facet sink condition, and membership in one of the 80 rows. The 77 ordinary and three exceptional selections exhaust those rows and contradict saturation. The boundary-chain permanence criterion applies to the original equations. [Finite-rule interpretation](../../../Maths/SixSpeciesClassification/Averaged4eFiniteChecks.lean) · [Boundary coverage and permanence](../../../Maths/SixSpeciesClassification/Averaged4ePermanence.lean)

## Reproduce the proof

From the repository root with the pinned Lean dependencies, build and replay the theorem and all three certificate consumers.

```sh
lake build Maths.SixSpeciesClassification.Averaged4ePermanence
lake env leanchecker -v Maths.SixSpeciesClassification.Averaged4eFacetCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.Averaged4eSubfacesCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.Averaged4ePlacementCertificate
lake env leanchecker -v Maths.SixSpeciesClassification.Averaged4ePermanence
```

With Python 3.9 or later and CaDiCaL on the path, run from this directory

```sh
python check_coverage.py --solver cadical
```

To regenerate the trimmed input clauses, their rule identifiers and the LRAT traces, run the following from the repository root with the pinned Lean project built. The final option asks Lean to type-check a proof of the empty clause for each input.

```sh
lake env python research/six-species-classification/averaged-base/check_coverage.py --solver cadical --output averaged-replay --lean lean
```

The generator reads the signs directly from the canonical key. It uses the common Cramer sign, nested-invasion and graph constraints. The Profile A face-13 rule and difference comparisons are specific to that family and are omitted here. The saved files give the exact trimmed inputs and traces used in the table. [Generator](check_coverage.py) · [Certificate files](certificates/)
