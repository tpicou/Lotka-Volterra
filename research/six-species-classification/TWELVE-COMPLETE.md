# The twelve-interaction classification is complete

Among the 705,854,646 six-species sign classes with at most twelve off-diagonal interactions, 32,399,106 are qualitatively permanent. The cycle test excludes 673,337,551 classes. The remaining 117,989 contain a signed obstruction. This is the sparse part of the complete six-species criterion. [Full census](census.md) · [Local Lean proofs](FORMALIZATION.md)

The final two twelve-interaction cases use different arguments. `1c9530a20:140500800` combines four strict comparisons between actual population gains; their constants have a product strictly exceeding one. `562909610:540100400` retains the mean row4 and row2 inequalities, derives terminal bounds from physical residents, then proves a four- or five-factor product contradiction. Their local theorems cover 49 and 63 community families, respectively. Four-comparison proof · Independent review · Retained-population proof · Independent review.

Three further classes extend the averaged-population theorem with positive inputs. A stronger coefficient `Jstar=j+m/a` compensates for an additional inhibitory interaction in the local argument. Complete coverage closes the three new m=0 profiles; the four m>0 profiles require additional community families ([terminal-60 cases](TERMINAL60.md) and [positive-pair cases](POST-PROFILE-A.md)). [Full local theorem](continuation/advance-2026-11-27/AVERAGED-EXTENSION.md) · Independent reconstruction.

The combined positive-source/negative-terminal two-gap case `6e9518850:4c1418000` uses actual resident equations to establish the required signs before transforming weights. Its upper-branch comparison is `reff*N-R0*L>0`. [Proof](continuation/advance-2026-11-27/two-gap/SOURCE-TERMINAL-PROOF.md) · Independent sign review.

| Canonical key | Interactions | Fresh roots | Obligations |
|---|---:|---:|---:|
| `1c9530a20:140500800` | 12 | 4 | 13 |
| `562909610:540100400` | 12 | 6 | 18 |
| `5cc468c20:48028800` | 13 | 4 | 13 |
| `66a903320:60900100` | 13 | 6 | 15 |
| `6e9518850:4c1418000` | 14 | 10 | 31 |
| `76c1a2260:600a2000` | 14 | 6 | 15 |

All **36 fresh roots and 105 obligations** pass: **69 guarded analytic applications and 36 arithmetic refutations**. The arithmetic is independently checked by Z3 and proof-checking cvc5. The four independent symbolic reconstructions check 559 identities in total, alongside mathematical sign-order and malformed-guard reviews. The public augmentation reconstructs every new obligation and rejects 30 malformed coverage manifests. Augmentation audit · Independent integration review.

The new results complete two small optional-interaction families: four averaged-population profiles are all permanent; of eight two-gap profiles, six are permanent and two have an explicit all-positive directed cycle. These are template counts, not extra global closures. Exhaustive family and classifier audit.

The public verification composes 2,571 previously checked obligations with these 105 additions, totaling **2,676**. Every new public query matches its checked private query, and prior certificate records and verifier behavior are preserved. This is not one command rerunning all historical solver queries. No new Lean lemmas are claimed: the new sign arguments and dynamical bridge remain written mathematics supported by exact verification. Composed verification.
