# Preparation of the two arXiv papers

## First submission — the standalone counterexample

The seven-page manuscript gives a counterexample to four-motif containment. The formal results needed for this claim are complete. The paper cites proof revision `e96d54a685e62f3bbcd4cf03a542768bf6458aaa`. Its matrix, interior equilibrium, motif test, boundary attraction and open basin can be reviewed independently of the classification. [Manuscript](../counterexample/paper.pdf) · [Theorem and open basin](../../Maths/Counterexample/Counterexample.lean) · [Shared ecological definition and negative endpoint](../../Maths/Counterexample/Permanence.lean)

| Before submission | Status |
| --- | --- |
| Build and audit the cited Lean proofs, replay the counterexample dependencies and reproduce the rational checks. | Complete. The [current record](../../verification/verified/paper-1/) covers all 20 modules and includes the axiom transcripts. The rational checker covered all 2,880 motif injections. [Verification](verification/) |
| Check the manuscript byline, proof links, equations, references and final rendering. | The rendered PDF has seven pages and embeds all six fonts. Its proof links identify the tested commit. The author reviews the statement against Beldiman and Halanay’s question, the dynamics and the AI-use disclosure before submission. |
| Approve the submission metadata, license and arXiv preview. | Author action. The classification can proceed separately. |

Optional improvements include generating the printed tables from the checked data, running a focused Lean build in Linux CI and archiving a paper-specific release with a DOI. The pinned public proof and reproduction commands are already available.

## Second submission — the six-species classification

The [final assembly](../../Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean) proves the [locked classification](../../Maths/SixSpeciesClassification/Classification.lean) and ecological edge deletion. The [proof map](verification-review.md) follows both directions, including all [49 obstruction entries](obstruction-status.tsv) and the [680-key cohort](lean-coverage.tsv). Earlier size-specific targets belonged to the development plan for that proof.

| Before submission | What to verify |
| --- | --- |
| Author review | Compare the [definitions and bridges](permanence-review.md) with the statement in the paper. Review the byline, contributions, references, licenses and AI-use disclosure. |
| Proof and data | Identify a retrievable proof revision and its input manifest. Check installation and perform the [classification build, replay and audits](../../verification/README.md) on that exact revision. Record which dependencies were reused. |
| Orbit counts | Reproduce the [separate census](census.md) and independent count checks. The classification requires no orbit total. |
| Publication files | Freeze the [supplement](supplement/supplement.pdf) and [paper](paper.pdf) with working links to the tested artifacts. Check the printed catalogue, PDF hashes, page references, standalone and combined navigation, arXiv metadata and submission preview. |

The [older verification transcripts](verification/) document earlier revisions. They cannot establish a new release’s reproducibility or the author’s approval.
