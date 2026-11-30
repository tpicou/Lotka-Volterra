# H03, H11 and the H02 minimum

Eight classes have qualitative permanence certificates under the six-species census hypotheses. Seven complete H03 and H11 in Package D. The eighth is an H02 deletion minimum. [Census counts](census.json)

| Canonical class | Host | Retained roots | Obligations |
| --- | --- | ---: | ---: |
| `6a9928a10:601008a00` | H11 | 9 | 21 |
| `6e9928a10:641008a00` | H11 | 19 | 96 |
| `6ea928420:682008020` | H11 | 17 | 94 |
| `7259a2110:501900100` | H03 | 9 | 21 |
| `7659a2110:541900100` | H03 | 19 | 96 |
| `7698a2210:641020200` | H03 | 17 | 94 |
| `7a3c62110:580c02010` | H02 | 31 | 66 |
| `7aa868408:682028008` | H03 and H11 | 19 | 96 |

The five-support proof handles 29 selections. The applicability check binds the signed matrix to the physical resident faces at each use. It accepts 14 positive controls and rejects 385 controls with missing or inconsistent hypotheses. The H02 minimum closes by grouped arithmetic and fixed-support cuts alone.

From the six-species directory, run the following with cvc5 available to Python and AnchorScopes compiled from `AnchorScopes.cs`, `AnchoredItineraries.cs` and `AnchorArithmetic.cs`.

~~~sh
python -O check_eleven_mixtures.py --package frontier --z3 PATH_TO_Z3 --scope-command PATH_TO_ANCHORSCOPES
~~~

The checker regenerates the roots, all 584 obligations, and each full arithmetic formula before applying its recorded assertion subset. Both Z3 and proof-checking cvc5 must return UNSAT. [Class register](../../frontier-mixtures.tsv) · [Root manifests](../../frontier-mixture-proofs.jsonl) · [Assertion receipts](../../frontier-mixture-assertions.jsonl)
