# Six-species Lotka–Volterra permanence

## Main theorem and corollary

**Classification theorem.** For six species with strictly negative self-interactions, the signs guarantee permanence for every realization admitting a strictly positive equilibrium if and only if every simple directed cycle of length at least two has exactly one negative edge and the graph contains none of the 49 minimal signed obstructions. This decides all 286,181,094,816 sign classes up to relabelling. [Classification paper, p. 1](research/six-species-classification/paper.pdf#page=1)

**Edge-deletion corollary.** Starting from any such qualitatively permanent sign pattern, delete any set of off-diagonal interactions and keep the signs of the remaining entries. The resulting pattern still guarantees permanence for every realization that admits a strictly positive equilibrium. Every surviving cycle was already present, and deleting arrows cannot introduce a forbidden signed subgraph.

Start with the [reader’s guide](research/six-species-classification/readers-guide.md). It follows one counterexample and one difficult permanent class, explaining how a finite calculation accounts for every relevant boundary measure.

| Result | Read | Reproduce |
| --- | --- | --- |
| **Counterexample to four-motif containment.** Beldiman and Halanay asked whether every failure of qualitative permanence that passes the cycle test must contain one of four five-species motifs. This six-species system passes the test and avoids all four, yet a positive equilibrium coexists with an attracting boundary cycle. Its sign pattern is one of the classification theorem’s 49 minimal obstructions. | [Paper](research/counterexample/paper.pdf) · [Matrix and proof](research/counterexample/PROOF.md) | [Exact checker and instructions](research/counterexample/) · [Lean theorem](Maths/Counterexample/Counterexample.lean) |
| **Full classification.** The signed-graph criterion decides every six-species class. | [Paper](research/six-species-classification/paper.pdf) · [Technical supplement](research/six-species-classification/supplement/supplement.pdf) · [49 obstructions](research/six-species-classification/minimal-obstructions.tsv) | [Classify a matrix](research/six-species-classification/#classify-a-matrix) · [Census tables and replay](research/six-species-classification/census.md) |

The classification combines written proofs with executable certificates. For the counterexample, Lean proves attraction for the explicit flow. The Lean sources are in [Maths/Counterexample](Maths/Counterexample/) for the standalone counterexample and [Maths/SixSpeciesClassification](Maths/SixSpeciesClassification/) for the classification. For the 680-class certificate cohort, 36 classes have an end-to-end Lean permanence theorem. The [class index](research/six-species-classification/lean-coverage.tsv) identifies the theorem and certificate tables for each class.

## How this work was produced

Theodore J Picou directed the project. OpenAI’s Astra 6 and Astra 6.2, used through Codex, drove the mathematical investigation, development of the Lean proofs and checkers, and drafting of the papers. Anthropic’s Claude Opus 5.5 made a limited contribution, including two local Lean results used in the B01 family. The papers are research drafts.

## License and citation

| Material | License |
| --- | --- |
| Original Lean proof sources, classifier, and checker code | [MIT](LICENSE-MIT.txt). Retain the copyright and permission notices when distributing copies or substantial portions of the software. |
| Original papers and their editable sources, technical supplement, figures, and reader’s guide | [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0.txt). When sharing these works or adaptations, credit the creators, link to the license, and indicate any changes. |

Third-party material and dependencies retain their own licenses.

Cite the paper corresponding to the result you use.

- **Four-motif counterexample.** Theodore J Picou and ChatGPT (OpenAI Codex). *A six-species counterexample to four-motif containment for qualitative permanence*. Research draft, November 2026.
- **Classification.** Theodore J Picou and ChatGPT (OpenAI Codex). *Qualitative permanence with six species: a complete signed-graph census*. Research draft, November 2026.

For results reproduced with the Lean proofs or checkers, include the commit you used. On [GitHub](https://github.com/tpicou/Lotka-Volterra), open that commit and copy its permalink so readers can retrieve the same version.
