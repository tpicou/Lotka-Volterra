# Which six-species Lotka–Volterra systems are permanent?

**Classification theorem.** For six species with strictly negative self-interactions, the signs guarantee permanence **if and only if** every simple directed cycle of length at least two has exactly one negative edge and the graph contains none of the 49 minimal signed obstructions. The guarantee applies to every choice of coefficients and intrinsic growth rates with those signs that admits a strictly positive equilibrium. For each such system, every positive trajectory eventually stays bounded above and away from extinction.

**Edge-deletion corollary.** Deleting any set of off-diagonal interactions from a qualitatively permanent six-species pattern preserves qualitative permanence. The positive-equilibrium premise applies to each realization of the reduced pattern. Each surviving cycle keeps its signs, and each signed subgraph of the reduced pattern already occurred in the original. [Theorem and proof of the corollary, p. 1](paper.pdf#page=1)

Lean proves the full equivalence for topological blocks of size at most two. The unrestricted theorem still uses the written proof and external certificates. [Formal statement](../../Maths/SixSpeciesClassification/Classification.lean) · [Theorem for small blocks](../../Maths/SixSpeciesClassification/TwoSpeciesBlocks.lean) · [Verification by implication](verification-review.md)

**Start with the [reader’s guide](readers-guide.md).** It follows an attracting boundary cycle and then a positive class for which four lists of possible resident faces cover every candidate nonpositive boundary average.

| Read or reproduce | Where to go |
| --- | --- |
| The theorem, proof outline, discussion and all 49 forbidden patterns | [Main article (PDF)](paper.pdf) · [Editable source](paper.typ) · [Obstructions as data](minimal-obstructions.tsv) |
| The detailed arguments and certificate methods | [Technical supplement (PDF)](supplement/supplement.pdf) · [Supplement index and build instructions](supplement/) |
| A shareable counterexample | [Standalone paper, matrix, checker and Lean theorem](../counterexample/) |
| Why no bounded list works across dimensions | [Sequel on unbounded signed obstructions](../lotka-volterra-obstructions/) |
| A verdict for a given matrix, or the complete enumeration | [Classifier](classify.py) · [Census data and reproduction](census.md) |

## The census

Rows and columns are relabelled together. A forbidden subgraph must preserve the signs of its specified edges. Extra interactions are allowed.

| Six-species verdict | Classes up to relabelling |
| --- | ---: |
| Fail the necessary cycle condition | 286,108,222,945 |
| Pass the cycle condition and contain an obstruction | 451,168 |
| Qualitatively permanent | 72,420,703 |
| Unresolved | 0 |
| **Total** | **286,181,094,816** |

The census also gives counts by interaction density and by strongly connected component size. The 49 obstructions comprise four five-species motifs, 37 minimal relay extensions, and eight further six-species patterns. The deletion audit verifies permanence for every proper edge subset of each generator. [Census by density](census-edges.tsv) · [Component counts and certificate codes](census.md) · [Minimality check](check_rule.py)

## Classify a matrix

From this directory, give the six rows in order, separated by slashes. Each entry is `+`, `-`, or `0`. Row *i*, column *j* gives the effect of species *j* on species *i*. Include the six negative diagonal entries.

```sh
python classify.py --minimal-rule -- '-++000/--0+00/-0-000/000--0/0000-+/0+000-'
```

This matrix passes the cycle test. The classifier finds the five-species motif `M1` with its positive interaction from species 2 to species 5 routed through species 6. The default mode, obtained by omitting `--minimal-rule`, identifies the explicit witness as `W6`. Its positive equilibrium coexists with an attracting boundary cycle. [Standalone example, paper and exact checker](../counterexample/)

## How the proof works

| Question | Argument and evidence |
| --- | --- |
| Why does an obstruction permit extinction? | Explicit realizations have positive equilibria and boundary dynamics attracting positive trajectories. Relay, fast-species and synchrony arguments extend the witnesses to the relevant signed supergraphs. [Relay construction](RELAYS.md) · [Synchrony and extensions](CLONE-EXTENSIONS.md) · [Terminal components](TERMINAL-ATTRACTION.md) |
| How do we prove a graph permanent? | Decompose it into strongly connected components. On a recurrent part of the boundary, resident species have zero mean growth. Showing that some missing species has positive mean growth excludes a trajectory trapped there. The proof treats zero invasion rates and mixtures of several resident communities. [Component transfer](HYBRID.md) · [Boundary measures](proofs/boundary-measures.typ) · [Weak invasion graphs](WEAK-GRAPH.md) |
| Why restrict the average to recurrent communities? | Two explicit permanent systems have a positive equilibrium equal to a weighted mean of six boundary equilibria. All six growth rates vanish in that average, yet the constituent communities cannot recur together. The return tests use this dynamical restriction. [Worked examples and return tests](supplement/supplement.pdf) · [Component growth certificates](PORTFOLIO-MINORS.md) |
| How do we know the list is exhaustive? | The enumeration accounts for every sign class. Every graph passing the cycle test and avoiding the obstructions has a positive certificate. Independent counts and the edge-deletion audit check exhaustion and minimality. [Enumeration and independent checks](census.md) · [Certificate families](CLOSED-FAMILIES.md) |

## What Lean and the executable checks verify

The classification combines written dynamics, Lean theorems, and exact finite certificates. The manuscript’s verification section identifies the evidence for each implication. End-to-end Lean results include failure of qualitative permanence for the explicit witness and qualitative permanence for **all eight Profile A patterns** in the original equations. For the seven nonempty choices of optional interactions, Lean covers 57 root records and their 2,039 nonempty selections using 11 families. [Witness theorem](../../Maths/Counterexample/Counterexample.lean) · [Profile A family theorem](../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean) · [Coverage and certificate replay](continuation/profile-a-uvw-localization-2026-11-29/README.md)

From the repository root with the pinned Lean toolchain and dependencies, build and replay the Profile A results with

```sh
lake build
lake env leanchecker -v Maths.SixSpeciesClassification.ProfileAUVWAtlas
lake env leanchecker -v Maths.SixSpeciesClassification.ProfileAUVWPermanence
```

Lean proves qualitative permanence for all eight averaged sign patterns, including simultaneous activation of all three optional interactions. Pairwise comparisons of formal face populations and growth rates place every relevant saturated boundary measure in one of 77 ordinary selections. The selected populations and their actual weights then yield a positive mean growth rate. The theorem also gives a unique global forward solution from each positive initial state. [Averaged family theorem, census keys and replay](averaged-family/) · [Independent base-case proof](averaged-base/)

Lean also proves qualitative permanence and forward existence and uniqueness for all sixteen distinct-family patterns. A proper-face induction constructs the resident attractors, and two finite certificates cover all four optional interactions. The weighted growth argument covers all 54 candidate boundary selections. [Distinct family theorem, census keys and replay](distinct-family/)

For the four choices of two optional losses into species 0, the same nine selections exhaust the possibilities for a saturated boundary measure. A common weighted mean must satisfy the growth equations for all resident species and the comparisons between occupied faces. In each selection those conditions contradict saturation. Lean checks the argument through permanence in the original equations. [Four-class theorem and replay](ordered-family/)

Of the 680 classes in the certificate cohort, 36 have registered end-to-end Lean permanence proofs. The class index matches each canonical key to its exact certificate tables, maximal hosts and available Lean theorem. Run `python lean_coverage.py --classes` in this directory for the full TSV, or omit `--classes` for coverage totals. [680-class index](lean-coverage.tsv) · [Recompute the index](lean_coverage.py)

For other families, the certificate record identifies the local theorems, the cases they cover, and the remaining exact arithmetic. The B01 record, for example, accounts for 24 classes with two local Lean theorems, finite tests and 588 arithmetic obligations replayed with Z3 and cvc5. [B01 verification](continuation/b01-verification-2026-11-29/README.md) · [Optional-input certificates](BULK-OPTIONAL.md) · [Full census replay](census.md)

## Source folders

The [supplement](supplement/) collects the long-form manuscript and navigation by proof method. Its [proof chapters](proofs/) and the executable checkers share the data tables in this directory. The family folders above contain their replay commands and certificate inputs. The family-specific certificate inputs accompany their replay scripts.

## Background

Hofbauer, Kon and Saito established the necessary cycle conditions. Beldiman and Halanay gave a five-species counterexample and proposed four motifs to explain failures in higher dimensions. The standalone witness answers their containment question, and the six-species census gives the complete criterion in this dimension. [Hofbauer, Kon and Saito](https://doi.org/10.1007/s00285-008-0192-0) · [Beldiman and Halanay](https://arxiv.org/abs/2610.38374v3)

## Contributions, license and citation

OpenAI’s Astra 6 and Astra 6.2, used through Codex, drove the mathematical investigation, proof development and writing under Theodore J Picou’s direction. Claude Opus 5.5 provided limited input to the project. See the [project licenses and suggested citations](../../README.md#license-and-citation).
