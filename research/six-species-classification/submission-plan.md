# Preparation of the two arXiv papers

## First submission — the standalone counterexample

The six-page manuscript gives a counterexample to four-motif containment. The formal results needed for this claim are complete. The paper cites proof revision `f799b72c9f1ca72885f29108ef0e32b34d27f38e`. Its matrix, interior equilibrium, motif test, boundary attraction and open basin can be reviewed independently of the classification. [Manuscript](../counterexample/paper.pdf) · [Theorem and open basin](../../Maths/Counterexample/Counterexample.lean) · [Shared ecological definition and negative endpoint](../../Maths/Counterexample/Permanence.lean)

| Before submission | Status |
| --- | --- |
| Build and audit the cited Lean proofs, replay the two counterexample modules and reproduce the rational checks. | Complete. The axiom transcripts are public. The rational checker covered all 2,880 motif injections. [Verification](verification/) |
| Check the manuscript byline, proof links, equations, references and final rendering. | The rendered PDF has six pages and embeds all six fonts. Its proof links identify the tested commit. The author reviews the statement against Beldiman and Halanay’s question, the dynamics and the AI-use disclosure before submission. |
| Approve the submission metadata, license and arXiv preview. | Author action. The classification can proceed separately. |

Optional improvements include generating the printed tables from the checked data, running a focused Lean build in Linux CI and archiving a paper-specific release with a DOI. The pinned public proof and reproduction commands are already available.

## Second submission — the six-species classification

The release criterion for this project is a closed proof of `Maths.SixSpeciesClassification.Classification` under the reviewed definitions, followed by a clean audit and census replay. At present the theorem assembling the equivalence takes three hypotheses. [Locked target](../../Maths/SixSpeciesClassification/Classification.lean) · [Three proof obligations](../../Maths/SixSpeciesClassification/ClassificationObligations.lean)

| Work | Evidence required |
| --- | --- |
| Positive direction for components of size three and four | Derive an ordered-invasion or other sufficient certificate for every realization in each case, including input from upstream components. The order may depend on the realization. This tier contributes 39,354,259 positive-certificate classes. [Existing implication](../../Maths/SixSpeciesClassification/InvasionOrderWeights.lean) · [Structural tests](POSITIVE.md) |
| Remaining positive direction | Complete the localization of recurrent boundary measures used by the stronger tests, prove the five-species component transfer and check the five- and six-species families, including all 680 rows of the hard cohort. The common permanence predicate currently has closed endpoints for 36 rows. [Referee review](verification-review.md) · [Class ledger](lean-coverage.tsv) |
| Necessity and the negative direction | Complete cycle necessity for negative-product cycles with three or five negative edges. Prove the remaining 44 seed failures and extend failure to every admissible six-species host for the remaining 48 catalogue rows. For B1, connect its finite terminal estimates to a trapped positive trajectory. [49-row ledger](obstruction-status.tsv) · [W6 extension proof](../../Maths/SixSpeciesClassification/WitnessHosts.lean) |
| Exhaustive coverage | Prove that every labelled input is covered by the checked cases, or give a structural proof that bypasses enumeration. Checking an externally supplied list also requires proof of its exhaustion. State separately how the numerical orbit totals are obtained. [Census checks](verification/) |
| Final theorem and manuscript | Discharge all three obligations. Derive the ecological edge-deletion corollary and ecological minimality in the stated dimensions. Rerun the kernel checks, full build, axiom audit and census at the final public revision. Cite it in the paper and supplement. [Paper](paper.pdf) · [Supplement](supplement/supplement.pdf) |

A kernel-checked numerical orbit count, generation of the printed catalogue from the checked representation, and independent reproduction on another machine would strengthen the release. Keep the common definitions and both papers in one development repository with a separately citable revision for each submission.
