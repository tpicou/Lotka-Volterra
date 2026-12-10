# Technical supplement and verification materials

The [main article](../paper.pdf) states the classification and prints all 49 minimal obstructions. The [technical supplement (PDF)](supplement.pdf) contains the full dynamical arguments, the certificate methods and the individual case proofs. Its first page links to the key sections. The [reader’s guide](../readers-guide.md) follows one negative and one positive verdict.

| To inspect | Start here |
| --- | --- |
| The explicit counterexample, its coefficients and the four connecting orbits | [Standalone example and checker](../../counterexample/) · [Supplement proof](../proofs/relay-witness.typ) |
| Why recurrence permits a finite list of occupied supports, including zero invasion rates | [Resident faces and return measures](../proofs/boundary-measures.typ) · [Weak invasion graphs](../WEAK-GRAPH.md) |
| Why block decompositions permit time-dependent upstream forcing | [Component-transfer proof](../proofs/component-transfer.typ) |
| How negative witnesses extend to signed supergraphs | [Fast relays](../RELAYS.md) · [Broken synchrony](../CLONE-EXTENSIONS.md) · [Terminal boundary attraction](../TERMINAL-ATTRACTION.md) |
| How the difficult positive example is replayed | [Shared orders and single-class replay](../ORDERED-MIXTURES.md#replay-the-reader-guide-class) · [Certificate settings](../ordered-mixture-proofs.tsv) |
| Which class has which evidence | [Census and certificate codes](../census.md) · [680-class theorem and certificate index](../lean-coverage.tsv) · [Obstruction catalogue](../minimal-obstructions.tsv) |
| Which proofs reach the original equations in Lean | [Counterexample](../../counterexample/LEAN.md) · [Profile A](../../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean) · [Averaged](../averaged-family/) · [Distinct](../distinct-family/) · [Two optional losses](../ordered-family/) |

The [supplement source](supplement.typ) includes the [proof chapters](../proofs/) and reads the census tables in the classification directory. To rebuild both PDFs with Typst from `research/six-species-classification`, run

```sh
typst compile paper.typ
typst compile --root . supplement/supplement.typ
```

For the single-PDF edition, install `pypdf==6.21.4` and run
`python supplement/combine.py classification-with-supplement.pdf` from the same
directory. The combined file preserves the supplement's internal links and gives
it a separate bookmark and page labels. [arXiv PDF submission instructions](https://info.arxiv.org/help/submit_pdf.html)

The case-specific checker scripts, tables and certificate traces are distributed with their repository paths so the commands in the papers can be replayed from a clean checkout. For individual arithmetic and kernel checks, use the instructions beside the corresponding family. For the full enumeration, use the [census reproduction commands](../census.md#files-and-reproduction).

