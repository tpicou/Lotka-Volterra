# Positive inputs and averaged populations

Positive-input and averaged-population arguments give certificates for the 27 classes below. Lean formalizes the population signs, source and terminal comparisons, and reduced-cone inequalities. [Local Lean proofs](FORMALIZATION.md)

The row-five theorem now permits two further positive inputs into row1. Its key step proves the actual population comparison `D2*(sigma+Y)=h*A11+(g+hd)*u11+i*C11>0`, after establishing the required signs. This replaces an unsupported sign assumption on Y and covers every optional-zero boundary. Complete coverage closes 22 previously open classes.

Allow seven optional magnitudes d,e,t,ell,m,p,q in the displayed template, each zero or strictly positive. The exact rule is **e*(p+q+t)=0**: 72 permanent profiles and 56 explicit positive-cycle failures among 128 distinct classes. Fifty positive profiles were already classified; 22 are new here. This is a fixed-sign template result, not 128 new global closures. [Full proof](continuation/innovate-2026-11-27/ROW-ONE-PROOF.md) · Independent review · Exhaustive family/classifier audit.

The twelve-interaction class `1c9530a20:40430800` is closed by averaging actual source and terminal populations, then combining two strict product comparisons. The proof covers 49 community families and weak invasion boundaries. Proof · Independent review.

The thirteen-interaction class `7ae850808:a6800008` transfers the two-gap proof to positive source feedback. It verifies the changed row1 gains, deletes an additional community using its two positive missing-species rates, and preserves the two complementary population branches. [Proof](continuation/innovate-2026-11-27/two-gap/FEEDBACK-PROOF.md) · [Definitions and references](continuation/innovate-2026-11-27/two-gap/PROOF-REFERENCES.md) · Independent mathematical review.

The twelve-interaction class `4e4509620:440500400` uses an affine coefficient comparison on averaged actual populations. Its additional source53 sector requires a new strict bound from the physical terminal inequalities. All 77 local families have been independently reviewed and complete 8-root coverage passes. [Core](continuation/innovate-2026-11-27/rectangles/CORE-4E.md) · Averaged extension · [Source53 compensation](continuation/innovate-2026-11-27/rectangles/SOURCE53-4E.md) · Independent source53 review.

The negative-terminal transfers `6ea518420:4c2418000` and `6eb928420:63828000` recover the missing signs directly from actual terminal populations. A new strict product comparison replaces an inequality that need not hold after adding the negative interaction. Their 23 fresh roots and 89 obligations all pass, including the optional-feedback zero boundary. [Proof](continuation/innovate-2026-11-27/two-gap/NEGATIVE-TERMINAL-PROOF.md) · Independent review.

| Canonical key | Interactions | Fresh roots | Obligations |
|---|---:|---:|---:|
| `1c9530a20:40430800` | 12 | 4 | 13 |
| `4e4509620:440500400` | 12 | 8 | 20 |
| `66398a420:63808000` | 13 | 12 | 57 |
| `663998420:63808000` | 13 | 16 | 37 |
| `6639a8420:63828000` | 13 | 12 | 33 |
| `6e390a420:63808000` | 13 | 13 | 58 |
| `6e3918420:63808000` | 13 | 15 | 60 |
| `6e3928420:63828000` | 13 | 13 | 58 |
| `6ea518420:4c2418000` | 13 | 10 | 31 |
| `7a5988810:a0980010` | 13 | 14 | 59 |
| `7ae850808:a6800008` | 13 | 13 | 58 |
| `5e35a8420:63120000` | 14 | 19 | 64 |
| `5e39a8420:63920000` | 14 | 13 | 58 |
| `5e3d28420:63920000` | 14 | 17 | 62 |
| `66399a420:63808000` | 14 | 18 | 63 |
| `6639aa420:63828000` | 14 | 12 | 57 |
| `6639b8420:63828000` | 14 | 19 | 40 |
| `6e398a420:63808000` | 14 | 14 | 59 |
| `6e3998420:63808000` | 14 | 20 | 65 |
| `6e39a8420:63828000` | 14 | 14 | 59 |
| `6eb928420:63828000` | 14 | 13 | 58 |
| `3ee8f0220:648e0000` | 15 | 22 | 67 |
| `6e399a420:63808000` | 15 | 20 | 65 |
| `6e39aa420:63828000` | 15 | 14 | 59 |
| `6e39b8420:63828000` | 15 | 23 | 68 |
| `78d4f2210:5014d0000` | 15 | 20 | 65 |
| `3ee8f2220:648e0000` | 16 | 23 | 68 |

The batch covers **411 fresh roots and 1,461 obligations: 1,050 analytic applications and 411 arithmetic refutations**. Arithmetic is replayed by Z3 and proof-checking cvc5. Independent symbolic reconstructions check the literal face equations, and malformed local guards and coverage manifests are rejected. All-public augmentation audit · Independent integration review.

The complete public verification composes the preceding 1,110 checked obligations with these 1,461 additions, totaling 2,571. Every new public query is regenerated identically; old verifier code and certificate records are preserved. This is not a claim that one final command reran every solver query. No new Lean lemmas are claimed in this checkpoint; the new case-specific sign arguments and global dynamical bridge remain written proofs supported by exact checks. Composed verification.
