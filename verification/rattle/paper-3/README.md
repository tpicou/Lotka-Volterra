# Paper 3 · Unbounded obstructions

The [paper](../../../research/lotka-volterra-obstructions/paper.pdf) constructs a counterexample for each finite cutoff. The [claim map and mathematical review](review.md) connect the 34 selected results and the separately checked outgoing classification to their uses in the proof. The [original replay](../../verified/paper-3/) covered 63 project modules with Lean 4.34.1. Both AnTT kernels accepted all four checks below with zero refusals and omissions. Counts overlap and items are per kernel.

| Selection | Named results | Declarations reached | Items | All emitted declarations | Items |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Main list](main/roots.txt) | 34 | [40,584](main/named-verdict.txt) | 49,765 | [40,621](main/all-verdict.txt) | 49,802 |
| [Outgoing classification](outgoing/roots.txt) | 1 | [38,650](outgoing/named-verdict.txt) | 47,555 | [38,684](outgoing/all-verdict.txt) | 47,589 |

The [additional theorem](outgoing/results.json) concerns complete nonnegative trajectories. A trajectory approaching a specified node backwards in time stays there or follows its outgoing connection with **one fixed time translation**. The [proof notes](../../../research/lotka-volterra-obstructions/proof.md) also distinguish the open sets supplied by cycle attraction and by the population-product argument.

**Scope of the example.** The arbitrary-cutoff proof is independent of the six-species classification. The introduction cites that classification. In the two-relay example the [arithmetic checker](../../../research/lotka-volterra-obstructions/verify.py) verifies all seven deletions against the finite criterion. The implication from those tests to qualitative permanence uses Paper 2’s [sufficiency theorem](../../../Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean). This cited step retains its [Lean verification](../../verified/classification/). The Paper 3 runs confer no AnTT verdict on Paper 2, the seven instances as standalone theorems or the classifier binary.

The [original](main/lean-4.34.1.txt) and [compatibility](main/lean-4.35.0.txt) query outputs match exactly. Only the temporary build copy of `FamilyFlow` needed an explicit constant real family in `contDiff_apply` for mathlib 4.35. The original source stays intact. See the [checked statements](main/results.json), [shared translation review](../shared/) and [reproduction steps](../README.md).

The [reviewed manuscript](https://github.com/tpicou/Lotka-Volterra/tree/44297d98a44374d6ab80a68d6a82be32d1ecd35e) supplies the line numbers in the review. The manuscript adds the AnTT check alongside the Lean proof in the introduction and gives its scope in the verification section. The mathematical argument and theorem statements are unchanged.
