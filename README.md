# Lotka–Volterra qualitative permanence

**Papers 1–5 · Verified 20 December 2026.** All five Lean targets compiled without warnings and passed kernel replay with Lean 4.34.1. [Verified proof revision](https://github.com/tpicou/Lotka-Volterra/tree/e96d54a685e62f3bbcd4cf03a542768bf6458aaa) · [Recorded results and checks](verification/verified/) · [Classification replay](verification/README.md)

| Paper | Manuscript | Modules replayed | Reproduce |
| --- | --- | ---: | --- |
| 1 | [A six-species counterexample to four-motif containment](research/counterexample/paper.pdf) | 20 | [Witness and axiom checks](research/counterexample/LEAN.md) |
| 2 | [Qualitative permanence with six species](research/six-species-classification/paper.pdf) · [Supplement](research/six-species-classification/supplement/supplement.pdf) | 2,890 | [Full proof and 15 input archives](verification/README.md) |
| 3 | [No bounded forbidden-subgraph test](research/lotka-volterra-obstructions/paper.pdf) | 63 | [Obstructions and relay construction](research/lotka-volterra-obstructions/#replay) |
| 4 | [When species elimination preserves persistence](research/lotka-volterra-species-elimination/paper.pdf) | 63 | [Deletion tables and cycles](research/lotka-volterra-species-elimination/#replay) |
| 5 | [Which persistence weights survive species elimination?](research/lotka-volterra-surviving-weights/paper.pdf) | 71 | [Weight synthesis and examples](research/lotka-volterra-surviving-weights/#replay) |

The paper targets share modules. The default build checks 756 modules. The separate classification audit checks 537,348 project declarations including 480,186 theorems. Use `python -B verification/check_records.py` with Python 3.12 to check the saved results without compiling Lean. Only a fresh replay reruns the kernel.

### Independent checks with Rattle

Both AnTT kernels checked translations of **44 results from Paper 1** and **35 from Paper 3**. A mathematical review matched each checked statement and its definitions to the original Lean claim. The [Paper 1 evidence](verification/rattle/paper-1/) includes the supplementary invasion graph. The [Paper 3 evidence](verification/rattle/paper-3/) includes the outgoing-orbit classification. Its illustrative six-species calculation still cites Paper 2 for the implication to permanence. The arbitrary-cutoff theorem is independent of that citation.

See the [assumptions, reproduction steps and checksums](verification/rattle/). These checks cover the listed results and their translated dependencies. They confer no AnTT verdict on Papers 2, 4 or 5 or on the classifier executable.

## Test a sign matrix

Use the [Python classifier](research/six-species-classification/#classify-a-matrix) for a quick verdict with witnesses. The [Lean classifier](classifier/) runs against a completed proof build. Its [correctness theorems](classifier/Final.lean) connect both verdicts to the ecological definition. A negative verdict rules out a universal guarantee. It does not predict the fate of an individual realization.

The [recorded tests](classifier/evidence/results.json) cover 140 inputs, including all 49 obstructions. Lean checks parsing and the mathematical decision. The interpreter, launcher and operating system remain trusted.

## Six-species theorem and corollary

**Classification theorem.** For six species with strictly negative self-interactions, the signs guarantee permanence for every realization admitting a strictly positive equilibrium if and only if every simple directed cycle of length at least two has exactly one negative edge and the graph contains none of the 49 minimal signed obstructions. For each such realization, every positive start has a global positive solution. Common eventual lower and upper bounds work for all its positive trajectories, with entry times that may differ. [Classification paper, p. 1](research/six-species-classification/paper.pdf#page=1)

**Edge-deletion corollary.** Starting from any such qualitatively permanent sign pattern, delete any set of off-diagonal interactions and keep the signs of the remaining entries. The resulting pattern still guarantees permanence for every realization that admits a strictly positive equilibrium. Every surviving cycle was already present, and deleting arrows cannot introduce a forbidden signed subgraph.

Start with the [reader’s guide](research/six-species-classification/readers-guide.md). It follows one counterexample and one difficult permanent class, explaining how a finite calculation accounts for every relevant boundary measure.

**Lean proof.** Both statements are proved in [FinalAssembly.lean](Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean). The theorem covers every real six-by-six interaction matrix with strictly negative diagonal. A clean build and kernel replay covered all 2,890 modules used by this proof. To reproduce it, download the [15 input archives](https://github.com/tpicou/Lotka-Volterra/releases/tag/six-species-v1) and follow the [classification replay guide](verification/README.md). The default Lake build covers a separate, smaller set of modules. [Definitions](Maths/SixSpeciesClassification/Classification.lean) · [Proof map](research/six-species-classification/verification-review.md)

**Census.** A separate computation counts 72,420,703 qualitatively permanent classes among 286,181,094,816 sign classes up to simultaneous relabelling. The Lean equivalence requires no census total. [Tables and reproduction](research/six-species-classification/census.md)

Two short videos introduce the results. Both were generated by Claude Opus with Motion. [Six-species classification (2 min)](https://github.com/tpicou/Lotka-Volterra/releases/download/video-explainers/six-species-classification.mp4) · [Edge-deletion corollary (1 min 19 s)](https://github.com/tpicou/Lotka-Volterra/releases/download/video-explainers/edge-deletion-corollary.mp4)

## The counterexample

The [explicit six-species system](research/counterexample/) passes the cycle test and avoids all four proposed five-species motifs. A positive equilibrium coexists with an attracting boundary cycle. Its sign pattern is one of the 49 minimal obstructions. [Matrix and proof](research/counterexample/PROOF.md) · [Lean theorem](Maths/Counterexample/Counterexample.lean) · [Classify a matrix](research/six-species-classification/#classify-a-matrix)

The [definition review](research/six-species-classification/permanence-review.md) relates the five papers’ permanence statements. The [obstruction ledger](research/six-species-classification/obstruction-status.tsv) covers all 49 catalogue entries. The [class index](research/six-species-classification/lean-coverage.tsv) connects 680 positive classes to a collective Lean proof and the written certificates. [Preparation of the two arXiv papers](research/six-species-classification/submission-plan.md)

## Unbounded obstructions in arbitrary dimension

For every size cutoff $k$, there is a strongly connected sign pattern with negative self-interactions and exactly one negative arrow on each simple directed cycle of length at least two. Every signed subgraph on at most $k$ vertices is qualitatively permanent. Yet the full graph admits an integer realization with a positive equilibrium and a four-orbit boundary cycle that attracts a nonempty open set of strictly positive trajectories. The construction inserts unit-speed relays into one feedback loop. At each cutoff the loop is too long to fit in a candidate forbidden subgraph. [Paper and verification](research/lotka-volterra-obstructions/) · [Obstruction theorem](Maths/LotkaVolterraObstructions/StrongHosts.lean) · [Attractor theorem](Maths/LotkaVolterraObstructions/CycleAttractor.lean)

## Species elimination at original speed

The [two elimination manuscripts](research/lotka-volterra-elimination/) share one question. When a species is eliminated, can the original invasion weights still certify persistence of the retained targets? The [verification record](research/lotka-volterra-elimination/verification/elimination/) covers both clean builds, the separate kernel replays and checks of the printed tables against the Lean data.

The [standalone project](research/lotka-volterra-elimination/) contains the 77 modules needed for these two papers. Its Lean files and both manuscripts agree byte for byte with the corresponding files in the full project. Use a fresh build directory for each paper. Neither requires the classification data archives.

### When species elimination preserves persistence in Lotka–Volterra systems

**Paper 4** examines seven six-to-five-species reductions. Three satisfy the nonnegative-lift condition. The other four account for all 85 negative lifts among 294 feasible face and support pairs. All seven retain the original weights with an attained minimum invasion score of one. Separate checks of the connections and their stability establish attracting boundary cycles before and after deletion. The selected species persist on their respective faces even as whole-system permanence fails.

[Paper 4 (PDF)](research/lotka-volterra-elimination/research/lotka-volterra-species-elimination/paper.pdf) · [Proof map and reproduction](research/lotka-volterra-elimination/research/lotka-volterra-species-elimination/) · [Lean statements](research/lotka-volterra-elimination/research/lotka-volterra-species-elimination/ReadFour.lean) · [63-module replay](research/lotka-volterra-elimination/verification/elimination/paper-4/kernel.txt)

### Which persistence weights survive species elimination?

**Paper 5** decides whether one weighting works on both sides of a scalar deletion with rational coefficients. At a nonzero pivot the search returns rational weights or rules out every real common weighting. A separate linear test handles prescribed weights for an invertible block. In model 2088412, deleting species 1 defeats a valid source weighting. The search finds (1, 1, 1, 2, 0), and Lean proves persistence of the retained targets on an explicit invariant box.

[Paper 5 (PDF)](research/lotka-volterra-elimination/research/lotka-volterra-surviving-weights/paper.pdf) · [Proof map and reproduction](research/lotka-volterra-elimination/research/lotka-volterra-surviving-weights/) · [Lean statements](research/lotka-volterra-elimination/research/lotka-volterra-surviving-weights/ReadFive.lean) · [71-module replay](research/lotka-volterra-elimination/verification/elimination/paper-5/kernel.txt)

## How this work was produced

Theodore J Picou directed the project. OpenAI’s Astra 6 and Astra 6.2, used through Codex, drove the mathematical investigation, development of the Lean proofs and checkers, and drafting of the papers. Anthropic’s Claude Opus 5.5 made a limited contribution, including two local Lean results used in the B01 family. The papers are research drafts.

## License and citation

| Material | License |
| --- | --- |
| Original Lean proof sources, classifier, and checker code | [MIT](LICENSE-MIT.txt). Retain the copyright and permission notices when distributing copies or substantial portions of the software. |
| Original papers and their editable sources, technical supplement, figures, and reader’s guide | [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0.txt). When sharing these works or adaptations, credit the creators, link to the license, and indicate any changes. |
| Video explainers | The CC BY 4.0 license excludes both videos. |

Third-party material and dependencies retain their own licenses. See the [Mathlib attribution and Apache 2.0 notice](verification/README.md#distribution) for the LRAT replay. The table covers the repository contents. The license table does not grant additional rights in third-party material bundled with the proof inputs.

Cite the paper corresponding to the result you use.

- **Four-motif counterexample.** Theodore J Picou. *A six-species counterexample to four-motif containment for qualitative permanence*. Revised draft, December 2026.
- **Classification.** Theodore J Picou. *Qualitative permanence with six species: a complete signed-graph census*. Revised draft, December 2026.
- **Unbounded obstructions.** Theodore J Picou. *No bounded forbidden-subgraph test for Lotka–Volterra permanence*. Research draft, December 2026.
- **Species elimination.** Theodore J Picou. *When species elimination preserves persistence in Lotka–Volterra systems*. Research draft, December 2026.
- **Surviving weights.** Theodore J Picou. *Which persistence weights survive species elimination?* Research draft, December 2026.

For the proofs, cite [revision `e96d54a685e6`](https://github.com/tpicou/Lotka-Volterra/tree/e96d54a685e62f3bbcd4cf03a542768bf6458aaa). For the manuscript or a checker, also record the exact revision you used. The [six-species release](https://github.com/tpicou/Lotka-Volterra/releases/tag/six-species-v1) supplies the unchanged archives listed in the [input manifest](verification/archives.tsv).
