# When species elimination preserves persistence in Lotka–Volterra systems

**The face theorem.** Eliminate a common target resident using the scalar Schur complement at the original speed. If every reduced boundary equilibrium missing a retained target has nonnegative reconstructed abundance for the eliminated species, the original persistence weights certify the retained targets. A zero lift is allowed. With the remaining loss, endpoint and ambient stability certificates, the corresponding ordered cycle has an open basin of strictly positive initial conditions in each dimension. [Paper](paper.pdf) · [Editable source](paper.typ) · [Face theorem](../../Maths/LotkaVolterraRelayReduction/NonnegativeLift.lean) · [Cycle theorem](../../Maths/LotkaVolterraRelayReduction/LiftCycle.lean)

**The seven-model theorem.** Each of the seven six-to-five-species deletions has five connecting faces. On every relevant reduced equilibrium the stored weights from the corresponding source face, restricted to retained species, give a weighted invasion rate of at least one. Each model attains equality. Three models satisfy the nonnegative-lift condition. The other four have 85 negative lifts between them, and still pass the original-weight test. The reduced cycles and their positive open basins are proved using those weights. The 490 support tests concern these seven realizations. They give no sign-pattern guarantee for arbitrary coefficients. [Lean theorem and equality witnesses](../../Maths/LotkaVolterraRelayReduction/CatalogueWeights.lean) · [Lift verdicts](../../Maths/LotkaVolterraRelayReduction/CatalogueLifts.lean) · [Exact checker](catalogue_weights.py)

## From each statement to its proof

The [reader file](ReadFour.lean) joins the cycle conclusions, weight margin, lift verdicts and exact table semantics in `table_and_cycles`. It reports the axioms of 11 results.

| Paper | Lean entry point |
| --- | --- |
| Theorem 1 | [NonnegativeLift](../../Maths/LotkaVolterraRelayReduction/NonnegativeLift.lean) proves `inherit_weights` and `target_persists`. The input coefficients are rational and the states and face weights are real. |
| Lemma 2 | [ProfileDomination](../../Maths/LotkaVolterraRelayReduction/ProfileDomination.lean) proves `weighted_margin`, `separator`, and the N1 and 2088412 origin comparisons. |
| Corollary 3 | [LiftCycle](../../Maths/LotkaVolterraRelayReduction/LiftCycle.lean) proves `preserves_cycle`. Read the full finite inputs in [CatalogueInput](../../Maths/LotkaVolterraRelayReduction/CatalogueInput.lean) and the endpoints in [CertifiedBasin](../../Maths/LotkaVolterraRelayReduction/CertifiedBasin.lean). |
| Theorem 4 | `seven_end_to_end` in ProfileDomination combines [all seven matched cycles](../../Maths/LotkaVolterraRelayReduction/Catalogue.lean), the original-weight proofs and [failure of permanence](../../Maths/LotkaVolterraRelayReduction/CycleNonpermanence.lean) for both systems. |
| Table 1 | [SupportTable](../../Maths/LotkaVolterraRelayReduction/SupportTable.lean) proves `exact_entry` for all real states. [CatalogueSupports](../../Maths/LotkaVolterraRelayReduction/CatalogueSupports.lean) proves `all_rows` and `totals`, including the 294 feasible pairs and 85 negative heights. |

## Replay

The [verification record](../../verification/elimination/) contains the clean build, [reader transcript](../../verification/elimination/paper-4/statements.txt), [kernel replay](../../verification/elimination/paper-4/kernel.txt) and [catalogue check](../../verification/elimination/paper-4/examples.txt).

Use a fresh checkout for this target with Elan and Python 3.10 or later. Run these commands in the standalone project at `research/lotka-volterra-elimination`. The package treats compiler warnings as errors. The large classification archives are unnecessary.

~~~sh
python -B research/lotka-volterra-species-elimination/catalogue_weights.py
python -B research/lotka-volterra-species-elimination/support_table.py
lake exe cache get
lake --wfail build Maths.LotkaVolterraRelayReduction
lake env python scripts/check_elimination.py 4
~~~

The Python commands compare the [original](../six-species-classification/witnesses-original.json) and [pruned](../six-species-classification/witnesses-pruned.json) inputs against the Lean data and regenerate the proposed tables in memory. Both programs accept `--write` for explicit regeneration. The rational row generator stops on a singular support. The Lean implications use the rows directly and need no inverse of a resident system. The JSON comparison and the transcription of the mathematical claims into the article are outside the Lean kernel.

The [audit](../../Maths/LotkaVolterraRelayReduction/Audit.lean) checks declarations by originating module including private proofs, the common permanence definition and the cycle bridge. It allows only `propext`, `Classical.choice` and `Quot.sound`. The [replay script](../../scripts/check_elimination.py) compares the audit’s import closure with the target, checks the reader and requires exactly 63 distinct project module reports from Lean’s kernel. Use separate build directories for each paper.

Rebuild the manuscript with `typst compile paper.typ` in this directory.
