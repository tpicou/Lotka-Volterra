# Six-species Lean classifier

This program answers whether **every** realization of a sign matrix with a strictly positive equilibrium has the permanence and global positive solution guarantees in [`EcologicalPermanence`](../Maths/SixSpeciesClassification/Classification.lean). A negative answer denies the universal guarantee. Individual realizations can behave differently.

Use a trusted, completed [classification build](../verification/README.md). For a standalone Python alternative and explanations of individual witnesses, see the [classification guide](../research/six-species-classification/).

## Classify a matrix

Run from the repository root. Replace `BIN`, `PACKAGES` and `OUT` with the same toolchain directory, Lake package directory and completed build directory used for the classification. Pass one argument after `--`. Each row gives the effects **on** one species. Column *j* describes the effect **of** species *j*. There must be six rows of six signs, exactly five slash separators, only `0`, `+` and `-` entries, and six negative diagonal entries.

~~~sh
python classifier/classifier.py --toolchain-bin BIN --packages PACKAGES --out OUT -- '-00000/0-0000/00-000/000-00/0000-0/00000-'
python classifier/classifier.py --toolchain-bin BIN --packages PACKAGES --out OUT -- '-++000/--0+00/-0-000/000--0/0000-+/0+000-'
~~~

The first matrix has no off-diagonal interactions. The second is witness W6 from Paper 1.

| Case | Output line | Stream | Exit status |
| --- | --- | --- | ---: |
| Positive | `qualitatively permanent` | stdout | 0 |
| Negative | `not qualitatively permanent` | stdout | 0 |
| Malformed matrix or wrong number of matrix arguments | `invalid input` | stderr | 2 |

These outcomes presume successful startup and functioning streams. Missing files, a different Lean version or a process failure are operational errors and carry no mathematical verdict. The launcher checks the Lean binary and the 56 project objects reachable from `GraphDecision` against local receipts. It assumes the receipts, package cache and operating environment are trusted.

## Check the proofs and tests

Use Python 3.12 and the locked Lean 4.34.1 and mathlib versions. Replace `REPORTS` with a fresh directory outside the checkout, proof build and external dependencies.

~~~sh
python classifier/classifier.py --toolchain-bin BIN --packages PACKAGES --out OUT --verify REPORTS
~~~

The command checks the clean proof checkout, dependency cache, graph and all 2,890 receipts. It compiles and kernel-replays the decision module, declaration audit and final composition in sequence with warnings treated as errors. The final proof imports the whole classification, so allow the [full replay memory and paging budget](../verification/README.md#classification-build). Ordinary matrix queries only load the graph decision and its dependencies.

If reusing objects from an earlier proof-only revision, add `--project PROOF_CHECKOUT` pointing to the exact clean revision in `OUT/identity.json` with its [archived inputs](../verification/archives.tsv) installed. The verifier requires the same proof graph and replay harness.

- [DecisionCli.lean](DecisionCli.lean) checks the character grammar, diagonal and sign of every entry. It proves that malformed inputs are precisely the inputs with no verdict. It also proves equivalence to [GraphDecision.accepts](../Maths/SixSpeciesClassification/GraphDecision.lean) and invariance under any simultaneous row and column permutation.
- [Audit.lean](Audit.lean) checks the transitive axioms of all declarations in the CLI module, including generated declarations.
- [Final.lean](Final.lean) combines the graph decision theorem with [FinalAssembly.classification](../Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean). For any real matrix matching the parsed signs, including zeros, `LVDecision.positive_iff` and `LVDecision.negative_iff` characterize both verdicts. The graph decision tests every simple cycle of length two through six and all injective placements of the 49 signed obstructions. Extra host edges are permitted.
- [Batch.lean](Batch.lean) and [cases.py](cases.py) compare the same decision function with `classify.py --minimal-rule`. The 140-case suite covers malformed input, a transpose with a different verdict, cycles of each length with zero, one or two negative edges, W6, an additional host interaction, all catalogue entries and simultaneous relabelings. Five-species patterns are padded with an isolated sixth species. The optional `--exhaustive` flag also enumerates every off-diagonal edge subset and every permutation of each full pattern. That extended suite can take many hours.

## Verification boundary

The [recorded run](evidence/results.json) used [proof revision e96d54a6](https://github.com/tpicou/Lotka-Volterra/tree/e96d54a685e62f3bbcd4cf03a542768bf6458aaa). All 48 CLI declarations and the three final theorems passed the axiom audit. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. All 140 standard regression cases matched. The extended suite has no recorded run.

Lean verifies the mathematical decision on strings and its equivalence to the ecological proposition. The Python launcher invokes Lean’s interpreter. Argument delivery, I/O, the compiler, interpreter, runtime and host system remain trusted. This release makes no claim of machine-code verification.
