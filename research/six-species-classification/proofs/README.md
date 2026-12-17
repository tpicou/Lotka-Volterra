# Proof chapters

These Typst chapters are included by the [technical supplement](../supplement/). Cross-references resolve when the supplement is compiled as a whole.

- [The relay counterexample](relay-witness.typ) gives an explicit system and its attracting cycle. The [standalone folder](../../counterexample/) includes the same example with its arithmetic checker and Lean entry point.
- [Resident faces and return measures](boundary-measures.typ) proves the reduction to positive masses on recurrent resident sets. [Component transfer](component-transfer.typ) treats upstream input in reducible diagrams.
- [Saddle certificates](saddle-certificates.typ) and [quantitative traps](quantitative-traps.typ) give estimates for the negative witnesses.
- [Profile A](profile-a.typ), [the optional-input families](bulk-optional.typ) and [four independent inputs](bulk-four-input.typ) give examples of positive mixture exclusions. The [class index](../lean-coverage.tsv) connects all 680 difficult positive classes to a [single Lean theorem](../../../Maths/SixSpeciesClassification/Hybrid/Combined680.lean) and the certificate tables. It also indexes separate family proofs for 36 keys.

The scope notes in these chapters describe particular analytical methods and solver checks. The [general Lean proof](../verification-review.md) establishes the matrix criterion independently of the numerical census.
