# Permanence certificates for 25 thirteen-interaction classes

The [25 canonical classes](../../minimal-mixtures.tsv) use four combinations of arithmetic and local population arguments.

## How the 25 certificates work

- **20 classes** close by combining exact fixed-support exclusions with a grouped boundary-mixture query at every retained root. The hardest fixed-support formulas compare the same interaction coefficient at several abundance ratios. A proof can discard assertions to find a smaller infeasible system. The public checker regenerates the full formula, matches its hash and submits the recorded assertion subset to Z3 and proof-checking cvc5. [Arithmetic and structural receipts](../../minimal-mixture-assertions.jsonl)
- **Two B03 classes** use a new source-face argument. Face 27 adds species 0 to face 26. The proof works for either source or any positive mixture of them, including the endpoint where face 26 has zero weight. It also accounts for the optional faces 29 and 58. Fifty of the 120 applications involve more than six selected faces. Every remaining selection is checked in the finite enumeration. [Distinct-community proof](distinct/PROOF.md)
- **Two H14 classes** admit a positive input from species 1 to species 3. The eight rooted components have 280 nonempty selections. The existing finite rules exclude 266 and the new population comparison excludes the other 14. [Coupled-source proof](coupled/PROOF.md)
- **One H09 class** admits a positive input from species 4 to species 2. Two proper-carrier roots are infeasible. The 55 remaining roots close using 28 local source/terminal exclusions and 55 grouped arithmetic checks. [Terminal proof](terminal/PROOF.md)

The rebuilt scanner reproduces the archived root fields of all 40 starting minima. The public package has **1,205 obligations**, including **1,007 arithmetic obligations** and **198 structural obligations**. Structural checks include theorem applications and exhaustive finite coverage. The gate controls accept all 86 intended source/face combinations across the bound sign classes and reject 2,579 mutations. [Full manifests](../../minimal-mixture-proofs.jsonl)


## Reproduction

From the classification directory, compile the scanner [as described in the reader-guide replay](../../ORDERED-MIXTURES.md#replay-the-reader-guide-class). With the cvc5 Python package installed, run

~~~sh
python -O check_eleven_mixtures.py --package minimal --z3 PATH_TO_Z3 --scope-command PATH_TO_ANCHORSCOPES
~~~

For a Mono executable, pass `--scope-command mono PATH_TO_ANCHORSCOPES`.
