# Five further classes from the same priced-mixture argument

The [additional table](priced-refinements.tsv) contains five formerly open
six-species sign classes. These certificates use the ordinary optimizing
mixture, resident-weighted means, shared column comparisons and rational
abundance comparisons developed in [PRICED-MOMENTS.md](PRICED-MOMENTS.md).
They add no dynamical assumption and no additional condition on coefficient
magnitudes.

| Support mask | Negative mask | Interactions | Retained root queries | Other obligations |
|---|---|---:|---:|---:|
| `1cec28420` | `a028020` | 12 | 5 | 7 |
| `346c18c20` | `240018400` | 12 | 4 | 12 |
| `662918420` | `602008020` | 11 | 9 | 6 |
| `666898220` | `600090020` | 12 | 15 | 32 |
| `6668b0220` | `600090020` | 12 | 15 | 19 |

The complete manifest has 124 obligations: 48 grouped root queries, 59
fixed-support ratio queries, nine chart queries, three midpoint queries,
one infeasible-root query and four exact combinatorial exclusions. Thus 120
obligations are arithmetic formulas and four are checked by the existing
finite sign rules. The groups exclude every remaining selection of at most
six supports after the individually proved exclusions have been removed.

## Removing unnecessary conditions

The search also investigated an extreme optimizer and the ranks of its tight
growth rows. Twelve provisional fixed-support queries included a necessary
vertex condition. Every one of the resulting inconsistent assertion subsets
omitted that condition. The delivered manifests therefore remove all twelve
conditions and use the weaker ordinary ratio formulas instead.

The export compared every retained assertion and all declarations before and
after this change, then updated the full-formula hashes. The final checker
regenerates the ordinary formulas and independently proves the retained
assertions inconsistent. None of these five class certificates relies on
the new vertex or tight-row argument. That separate research remains in the
continuation note.

## Exact replay and its scope

The [checker](check_priced_refinements.py) regenerates the canonical cycle
roots from the signed graphs. It requires exact table/manifest agreement,
all expected root branches, every claimed fixed-support exclusion, and
one matching receipt for every obligation. It rejects missing, duplicate
or unused receipts, malformed root masks and incomplete solver results.
These checks also remain enabled under `python -O`.

For 58 arithmetic obligations the archive stores a subset of the full
formula's assertions. The remaining 62 arithmetic obligations use their
entire formulas. Every subset is selected only after verifying the SHA-256
hash of the regenerated full formula, keeps all its declarations, and adds
no assertion. Removing assertions weakens a formula: if that subset is
inconsistent, so is the original formula. Both Z3 and proof-checking cvc5
must report `unsat` for the same regenerated formula or subset. A timeout,
`unknown`, `sat`, malformed output or solver disagreement is a failure.

The three inherited controls require both solvers to admit the known
attracting N1 system in the ordinary and resident-weighted query forms, and
to exclude a diagonal independent-species example. The generic growth,
moment and scaling identities have their existing Lean proofs. Root
enumeration, linear-programming duality and the boundary-component
permanence reduction have the verification scope stated in
[PRICED-MOMENTS.md](PRICED-MOMENTS.md); this is not an end-to-end Lean
formalization of the five classification results.

From this directory, using the solver and scanner builds recorded in the
repository workflow:

```sh
python check_priced_refinements.py --z3 /path/to/z3 --seconds 120 \
  --scope-command /path/to/AnchorScopes
```

The inputs are the [proof manifest](priced-refinement-proofs.jsonl) and
[assertion selections](priced-refinement-assertions.jsonl). The replay needs
no private search directory or saved cycle transcript.

On 27 November 2026, the delivered checker completed this entire replay
under `python -O`: all five classes, 124 obligations and three controls
passed.
