# Feasible intermediate communities close an eleven-interaction case

The pattern `66290a420:602008020` is qualitatively permanent. Rows receive
effects from columns, and every indicated magnitude varies independently:

```text
-0000+
0-+0-0
00-+00
00--0-
0+00--
-00++-
```

The result assumes a positive full equilibrium. Its new ingredient is a pair
of local arguments forcing additional feasible communities into the same
invasion-graph component. Their price inequalities exclude six otherwise
unresolved selected mixtures. The rest of the certificate uses the existing
ordinary priced-mixture and chart formulas.

All species indices below are **zero based**. A support is encoded by the sum
of its species bits: for example, `12={2,3}`, `14={1,2,3}`,
`28={2,3,4}`, `30={1,2,3,4}`, and `41={0,3,5}`. A graph edge requires positive
growth for gained species at the source and nonpositive growth for lost
species at the destination. These are graph conditions; the argument does
not assert an actual trajectory between every pair of vertices.

## Removing a resident that does not affect the others

Suppose feasible communities 41 and 14 belong to the component, species 2
has positive growth at 41, and species 0 and 5 have nonpositive growth at 14.
Species 1 has no effect on the resident species 2 and 3 at 14. Removing
species 1 therefore leaves the same positive resident pair, which is a
feasible community 12. Its omitted species 1 has growth
`-A_11 x_1^14 > 0`. Growth rows 0 and 5 also do not depend on species 1,
so their growths at 12 equal those at 14. Consequently

```text
41 -> 12 -> 14
```

satisfies the graph conditions: the first edge gains species 2 and loses
species 0 and 5; the second gains species 1. Since both endpoints lie in
one strongly connected component, 12 lies in it too.

## Inserting the two singleton additions

Suppose communities 12 and 30 belong to the component, and both species 1
and 4 have strictly positive growth at 12. The resident pair 2,3 is
unaffected by these added species. Divide rows 1 and 4 by their positive
diagonal magnitudes. With the resident pair fixed, their equations are

```text
u + c v = p,       v - g u = r,       c,g,p,r > 0.
```

Positivity of community 30 gives
`u=(p-c*r)/(1+c*g)>0`, hence `p-c*r>0`. The singleton additions are therefore
feasible: community 14 has `(u,v)=(p,0)` and community 28 has `(u,v)=(0,r)`.
The missing species have respective invasion growths `r+g*p>0` and
`p-c*r>0`. Thus both paths

```text
12 -> 14 -> 30
12 -> 28 -> 30
```

lie in the same strongly connected component. The hypothesis `r>0` is
essential and is checked explicitly in the generator; positivity of 30
alone would not imply it.

## Why the added price inequalities are valid

The optimizer in [the priced-mixture argument](PRICED-MOMENTS.md) is chosen
over all feasible communities in the component. Its positive exposing price
has value at least beta at every such community, including the communities
just forced. The same price survives the reduction to at most six selected
communities. The new vertices need not receive positive mixture mass.

[forced_communities.py](forced_communities.py) checks the fixed pattern,
membership of the required endpoints among root or selected communities,
and each required growth-sign flag. It first applies the removal argument,
then the singleton-addition argument. It changes no growth signs and adds
only the resident equations and price bounds already used for root vertices.
No rank condition, nonlinear arithmetic cut, or additional atom-weight
constraint is retained in this certificate.

## Exact replay and its limits

The scanner regenerates **17 roots**. Two are infeasible. The other fifteen
grouped formulas exclude every remaining selection of at most six supports.
Their fixed-support cuts and all root queries total **52 arithmetic
obligations**:

| Method | Obligations |
|---|---:|
| Root feasibility | 2 |
| Ordinary grouped mixtures | 15 |
| Ordinary charts | 29 |
| Columns with forced communities | 6 |

Every obligation is an exact regenerated assertion subset checked UNSAT by
both Z3 and proof-checking cvc5. The full-formula SHA-256 and the assertion
indices bind each archived subset to its source. Removing assertions weakens
the formula, so an inconsistent subset excludes the full formula. Three
existing controls additionally require both solvers to admit the attracting
N1 example in two query forms and reject the diagonal example.

The query generator, complete root enumeration, LP-duality reduction and
invasion-graph permanence argument lie outside the local Lean lemmas below. See the [Lean proof map](verification-review.md) for the general sign criterion.
The local pair equations, singleton invasion gains and generic path insertion
are also checked in `Maths/SixSpeciesClassification/ForcedCommunities.lean`, which
compiled and passed a separate kernel replay. The pattern-specific zero
entries and applicability of these lemmas are checked by the written proof
and the generator guards.
The local implications above are elementary exact mathematical arguments;
the arithmetic obligations are independently checked solver results. SAT
relaxations and timeouts saved in the continuation folder are exploratory
and contribute no part of this positive verdict.

From this directory:

```sh
python -O check_forced_communities.py --z3 /path/to/z3 \
  --scope-command /path/to/AnchorScopes --seconds 120
```

The [manifest](forced-community-proofs.jsonl) and
[assertion archive](forced-community-assertions.jsonl) contain all obligations.
The checker rejects omitted or duplicate roots, missing or extra receipts,
invalid subset indices, mismatched regenerated hashes, and every solver
answer other than the required exact result.

## Six twelve-interaction extensions

The same local implications, with their matrix-entry guards checked in the
actual labels, also certify `3668b0220:304080020`, `666892220:600090020`,
`6a4851c08:600050c00` and `6e290a420:682008020`.
Each of these four has seventeen fresh roots and 52 arithmetic obligations.
Two more classes use the same guarded rules: `723862408:600060400` has
fifteen roots and 33 obligations; `766908420:700100420` has nineteen roots
and 54 obligations. Both have complete root and selector coverage, with no
excluded roots. The expanded package therefore has seven classes and
347 arithmetic obligations; the original 260 formulas and receipts are
unchanged. No additional mathematical rule is used for the last two cases.

The generic implementation first checks cycle admissibility. Thus every
principal resident block is nonsingular. This is needed in the pair rule:
the joint community and the base community solve the same unaffected base
equations, so their base populations agree. The removal rule likewise
checks the actual zero entries on the surviving resident and lost-growth
rows. Both rules check endpoint feasibility, the strict gains, weak losses
and proper support unions before inserting a community. Repetition is
valid by induction on the list of inserted vertices.

`check_generic_forcing.py` checks all 720 relabellings, rejects mutations of
protected zero entries and invalid cycle patterns, and evaluates the added
communities and edges at an exact rational positive control. It also checks
the known attracting N1 realization without excluding it. These controls
supplement the proof and the full solver replay; they do not replace them.
