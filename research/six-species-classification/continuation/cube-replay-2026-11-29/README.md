# H05, H09 and H10 cube certificates

These 34 classes have qualitative permanence certificates under the six-species census hypotheses.

| Canonical class | Host | Retained roots | Obligations |
| --- | --- | ---: | ---: |
| `2ecc2214c:2c8002000` | H05 | 61 | 91 |
| `38d870908:304040900` | H10 | 17 | 82 |
| `3cd870908:344040900` | H10 | 19 | 84 |
| `3ce8b0220:384080020` | H10 | 17 | 82 |
| `3e9c21a04:348001a00` | H10 | 19 | 54 |
| `3ec870908:344040900` | H10 | 19 | 84 |
| `3ec8b0220:384080020` | H10 | 17 | 82 |
| `3ed870908:344040900` | H10 | 19 | 84 |
| `3edc61a04:348001a00` | H10 | 31 | 96 |
| `3ee8b0220:384080020` | H10 | 17 | 82 |
| `3eeca2120:388002020` | H10 | 19 | 84 |
| `56a5a2120:500402020` | H10 | 17 | 82 |
| `56c198328:54c008200` | H09 | 4 | 11 |
| `5a9561c04:500401c00` | H10 | 20 | 85 |
| `5a9c61c04:500401c00` | H10 | 20 | 55 |
| `5a9d21c04:500401c00` | H10 | 20 | 52 |
| `5e9561c04:540401c00` | H10 | 31 | 96 |
| `5e9c61c04:540401c00` | H10 | 31 | 66 |
| `5e9d21c04:540401c00` | H10 | 31 | 96 |
| `5ea5a2120:580402020` | H10 | 19 | 84 |
| `5eaca2120:580402020` | H10 | 19 | 54 |
| `5ead22120:580402020` | H10 | 19 | 84 |
| `66650aa28:26100020` | H05 | 59 | 89 |
| `66c198328:64c008200` | H09 | 4 | 11 |
| `6e5851c08:640050c00` | H10 | 31 | 66 |
| `6e5858c08:640050c00` | H10 | 19 | 84 |
| `6e5870c08:640050c00` | H10 | 19 | 54 |
| `723d12164:23802000` | H05 | 67 | 97 |
| `74a528630:740408400` | H09 | 4 | 11 |
| `74e470508:10c040500` | H10 | 18 | 83 |
| `74ec51604:20c001600` | H10 | 29 | 94 |
| `76c198328:74c008200` | H09 | 4 | 11 |
| `78d4b0210:10c080010` | H10 | 18 | 83 |
| `78dc92110:20c002010` | H10 | 17 | 82 |

In H05 the [terminal proof](../minima-2026-11-29/terminal/PROOF.md) allows the independent nonnegative coefficients m, n and p. The three new literal bindings have m positive and respectively n, p, or both positive. The checker verifies every excluded proper-carrier root and solves the grouped query at every retained root after applying eligible terminal cuts.

In H09 the [coupled proof](../minima-2026-11-29/coupled/PROOF.md) allows n, o and j to vanish independently. For each new binding, four roots have 140 nonempty selections in total. The finite rules exclude 133 and the theorem excludes seven. This includes `56c198328:54c008200` with positive n and o and zero j. Its displayed species order in canonical labels is (0, 1, 4, 2, 3, 5).


Two of the H10 minima, `5a9d21c04` and `6e5858c08`, each use ten fixed-support ratio exclusions. Their retained assertion sets contain 206 to 367 assertions per ratio formula.

In H10 each selected-support cut is checked at its own root. A final grouped query excludes every other admissible mixture there. Across the three hosts the checker replays 2,435 obligations. Arithmetic receipts bind the full regenerated formula by SHA-256. Z3 and proof-checking cvc5 both return UNSAT on the recorded assertions. [Class register](../../cube-mixtures.tsv) · [Complete proof manifests](../../cube-mixture-proofs.jsonl) · [Assertion receipts](../../cube-mixture-assertions.jsonl)

From the six-species directory, build AnchorScopes from `AnchorScopes.cs`, `AnchoredItineraries.cs` and `AnchorArithmetic.cs`, then run the public checker with cvc5 available to Python.

```
python -O check_eleven_mixtures.py --package cube --z3 PATH_TO_Z3 --scope-command PATH_TO_ANCHORSCOPES
```

The frontier check finds 17 deletion minima and verifies positive certificates on all 253,935 proper edge subsets, counted separately per minimum. The signed-extension check identifies 6 positive exceptions across 70 admissible one-arc extensions.

The H10 starting selections record the first surviving root of each of the last 15 classes at the 630-class checkpoint. The nested-pair balance lemma applies at ten roots per class. The 15 complete manifests add 1,283 obligations to the cube replay and settle the remaining four original H10 minima, their ten intermediate superpatterns and the 16-interaction host.
