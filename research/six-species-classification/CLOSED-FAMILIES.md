# Two complete sign-and-deletion families

These families package existing sign-class certificates, including the sixth
priced-moment certificate, into complete rules for fixed labelled sets of
arrows. They do not represent millions of newly resolved isomorphism classes.
Every diagonal entry is negative. Each permitted off-diagonal arrow may be
positive, negative, or absent, independently.

## A twelve-arrow core with only three forbidden diagrams

Take the five reciprocal pairs

\[
 1\leftrightarrow5,\quad 2\leftrightarrow4,\quad
 3\leftrightarrow6,\quad4\leftrightarrow6,\quad5\leftrightarrow6
\]

and two further arrows `3 -> 5` and `5 -> 2`. This is the unsigned mask
`7238b0210`, with source-major bit `6*(source-1)+(recipient-1)`.

The simple directed cycles are precisely those five pairs and

\[
 3\to5\to6\to3,\qquad
 2\to4\to6\to5\to2,\qquad
 2\to4\to6\to3\to5\to2.
\]

A signing is qualitatively permanent if and only if each surviving cycle has
exactly one negative arrow and none of these three signed diagrams is present:

| Diagram | Required arrows | Negative arrows (all other required arrows are positive) |
|---|---|---|
| M1 | `2→4, 3→5, 4→2, 4→6, 5→6, 6→3, 6→4` | `3→5, 4→2, 4→6` |
| M3 | `2→4, 3→5, 4→2, 4→6, 5→6, 6→3, 6→4` | `2→4, 3→5, 6→4` |
| F1 | `1→5, 2→4, 3→6, 4→2, 4→6, 5→1, 5→2, 6→3, 6→5` | `1→5, 2→4, 6→3` |

Presence allows additional arrows anywhere else in the core. These are the
only placements of any published obstruction in this labelled unsigned graph.
The verifier checks that statement directly against the full obstruction list.

## Two seventeen-arrow extensions

To the core add the four arrows

\[
 1\to3,\qquad 2\to6,\qquad3\to4,\qquad6\to1.
\]

For family H1 also permit `2 -> 3`. For family H2 instead permit `3 -> 2`.
Thus their unsigned masks are `7638b8b14` and `7638baa14`, respectively.
They are nonisomorphic unsigned graphs. Their common fixed-label intersection
has the sixteen arrows before the final alternative.

For either family the complete rule is: every surviving directed cycle must
contain exactly one negative arrow, and the signed graph must avoid the known
obstructions. The relevant obstruction types are the four five-species motifs
and their one-species relay extensions, together with
`N1, N2, T1, T2, F1, C1, B1`. The unsigned graph of `F2` does not embed. Unlike
the twelve-arrow core, these large families do not reduce to only three
obstruction placements.

## Exact counts

Counts are for sign/deletion assignments in the displayed labels. The union
row subtracts the common sixteen-arrow intersection exactly. It is not a count
modulo relabelling, and is not obtained by summing overlapping families.

| Family | All assignments | Permanent | Admissible failure | Cycle failure |
|---|---:|---:|---:|---:|
| Twelve-arrow core | 531,441 | 114,943 | 60 | 416,438 |
| H1 | 129,140,163 | 6,711,898 | 30,126 | 122,398,139 |
| H2 | 129,140,163 | 8,034,883 | 27,550 | 121,077,730 |
| H1 ∩ H2 in fixed labels | 43,046,721 | 3,083,020 | 12,171 | 39,951,530 |
| H1 ∪ H2 in fixed labels | 215,233,605 | 11,663,761 | 45,505 | 203,524,339 |

## Proof and verification

For every unsigned subgraph, compute its strongly connected components.
Every directed cycle lies in one component. The obstruction generators are
strongly connected and also lie in one component. Consequently signs on arrows
between components are free choices and can be counted by an exact power of
two. For each internal component enumerate all signings having exactly one
negative arrow per directed cycle. Compare the signed-obstruction verdict of
each with its certificate flag in the regenerated complete strong census.
The component transfer theorem gives the verdict for the whole graph.

The replay enumerates every unsigned subgraph, so every one of the `3^m`
assignments is counted exactly once by its present-arrow set and its signs.
It rejects any unresolved component or disagreement between the obstruction
rule and the census. It independently computes SCCs by transitive closure,
compares two canonical-label algorithms on every generated signed component,
and compares its exact-one search, SCC calculation and canonical labels with
independent small enumerations on all three-species signings. The earlier
531,441-assignment branched-cycle family is a useful separate regression:
this implementation reproduces all three of its previously recorded totals.

From the repository root, after regenerating `strong.tsv`:

```powershell
python research/six-species-classification/check_closed_families.py `
  --strong research/six-species-classification/strong.tsv `
  --output family-counts.json
```

This is an exact finite computation outside Lean. The dynamics are supplied by
the proof methods underlying the strong-census entries and the component
transfer theorem. The computation does not promote a numerical search failure
or a solver timeout to a mathematical verdict.

The final replay against the freshly regenerated complete strong export passed
on November 27, 2026, checking 127,323 distinct canonical signed components.
The saved [counts and source hashes](continuation/push-2026-11-27/structural/family-counts.json)
record that replay. After verification the checker was moved into this folder;
only its path-resolution line changed. The promotion record
links the verified and delivered script hashes. The prior branched-cycle
regression was rerun from the delivered location and reproduced all its totals.
