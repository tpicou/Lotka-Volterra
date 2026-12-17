# Two algebraic twelve-interaction extensions

The sign classes `76c890220:704000220` and `7a6850808:a6800008` are permanent.
Their arguments extend the [five-support proof](FIVE-SUPPORTS.md) and the
[four-support proof](FOUR-SUPPORTS.md), respectively. The full changed
equations, inequalities and verification scope are in the paper's
[twelve-interaction appendix](proofs/twelve-extensions.typ).

For the first class, added inhibition from species 6 to species 2 shifts
the lower bound for a coefficient. The threshold value remains a positive
multiple of the same bracket, and its slope is unchanged. A second,
mixture-independent argument rules out simultaneous feasibility of two
specific communities under a required weak invasion sign. Its exact checker
verifies seven principal determinants, 42 face equations and 23 further
identities.

For the second class, an added positive input from species 6 to species 1
preserves the strict comparisons after a controlled change in the growth
numerators. Adding one further community to a mixture gives an effective
growth bound by combining two weights. The resulting positivity certificate
has 39,804 positive integer coefficients. An independent SymPy expansion
matches both full coefficient dictionaries. The exact checker also verifies
six determinants, 36 face equations and six short identities, and reuses the
19,895-coefficient four-support certificate.

| Class | Fresh roots | Arithmetic obligations | Analytic exclusions |
|---|---:|---:|---:|
| `76c890220:704000220` | 17 | 24 | 25 selectors and five infeasible roots |
| `7a6850808:a6800008` | 13 | 50 | Eight selectors |

The 112-obligation package regenerates its entire root list and every formula.
Each analytic use checks the exact pattern, selected supports, resident
feasibility and required growth signs. An analytically infeasible root must
have no selector cuts and receives its own receipt. Every arithmetic
refutation is checked by both Z3 and proof-checking cvc5, including all three
existing controls. Hash-bound assertion subsets add no hypotheses.

From this directory:

```sh
python -O check_eleven_mixtures.py --package extended \
  --z3 /path/to/z3 --scope-command /path/to/AnchorScopes --seconds 120
```

The checked data are [the table](extended-mixtures.tsv),
[manifest](extended-mixture-proofs.jsonl) and
[assertion archive](extended-mixture-assertions.jsonl).
The helpers are `extended_five_supports.py`, `extended_four_supports.py`
and `extended_four_coefficients.py`. The new positivity arguments are
written proofs with independently checked exact arithmetic. See the [Lean proof map](verification-review.md) for the general sign criterion.
