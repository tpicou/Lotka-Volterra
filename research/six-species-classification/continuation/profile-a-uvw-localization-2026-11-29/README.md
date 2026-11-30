# Qualitative permanence for all eight Profile A sign patterns

The theorem `ProfileAFamily.qualitatively_permanent` covers all eight choices of the optional entries at (0,2), (1,5) and (5,4). When present, the first two entries are positive and the third is negative. It applies to original real interaction matrices under the positive-equilibrium premise. The theorem `displayed_binding` checks all 36 entries against the canonical classifier key for each choice. With all optional entries zero, the proof invokes the original Profile A theorem. [Family theorem](../../../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean) · [Base theorem](../../../../Maths/SixSpeciesClassification/ProfileAPermanence.lean)

For each of the seven nonempty choices, `boundary_coverage` places every saturated boundary measure in its scope in a recorded root. Lean verifies the 57 records and their 2,039 nonempty selections using 11 representative families with 381 selections. The eight `w` records reproduce the eight `uw` families in a different order. The `u`, `v` and `uv` records use the same four of those families. Coverage is proved separately for the zeros in each sign pattern. The seven sets of three refutations use 196,917 retained input clauses and 113,721 LRAT steps. [Atlas](../../../../Maths/SixSpeciesClassification/ProfileAUVWAtlas.lean) · [Coverage theorem](../../../../Maths/SixSpeciesClassification/ProfileAUVWPermanence.lean)

## The three finite statements

Use the displayed ordering of the six species and identify each face with its six-bit mask. For a given realization a face is physical when all its formal resident populations are strictly positive. The empty face is physical. An edge from $S$ to a different $T$ requires nonnegative growth at $S$ for each species gained and nonpositive growth at $T$ for each species lost. A selection is compensated on a set of species if each strictly positive rate on a selected face has a strictly negative rate of the same species on another selected face.

1. Every nonempty family of physical faces in a common omitted-species facet contains a vertex with no outgoing edge to that family.
2. For each nonempty, proper, physical outer face, every nonzero nonnegative mixture of strict physical subfaces has positive weighted growth for some resident of the outer face.
3. Suppose a set of proper physical faces has a predecessor and a successor at every vertex. Every nonempty selection of its vertices compensated on all six species lies in a single recorded root. On the selected faces, every required gain is strictly positive. Where the root has its weak flag, species 2 has nonpositive growth on selected face 35.

For statement 2, a mixture with all resident weighted rates nonpositive would give a nonempty compensated selection on the outer residents by taking the supports with positive weight. A positive summand must have a negative summand in the same row. Thus it suffices to refute even unweighted sign compensation.

## Growth and abundance in the same basis

Let $A$ and $r$ be the displayed normalized matrix and intrinsic vector. For a mask $S$, let $H_S$ have column $j$ equal to $-A_{:j}$ for $j$ resident and to the unit vector $e_j$ otherwise. Set $d_S=\det H_S$ and $z_S=H_S^{-1}r$. Every $d_S>0$ by the principal-minor property, including $d_\varnothing=1$. The resident entries of $z_S$ are the formal populations. Its absent entries are their formal growth rates. This also defines $z_S$ on infeasible faces.

Replacing column $i$ by $r$ makes $H_S$ and $H_{S\setminus\{i\}}$ identical. Cramer's rule therefore shows their $i$-th complementary coordinates have the same sign, including zero. For each face missing $i$, two atoms record whether its formal growth rate for $i$ is strictly positive or strictly negative. Both atoms are false at zero. Testing the positive atoms on the one-species deletions tests physicality, and the full face is physical by the supplied equilibrium.

For any source $S$, target $T$, and species $i$, multilinearity in the replaced column gives

$$
d_T z_{T,i}
= \sum_j \det\big(H_T[i\leftarrow H_S[:,j]]\big) z_{S,j}.
$$

The generator applies this identity at every missing target species and every different source. It also subtracts two such identities for the same species and source. The six target triples $(T_1,T_2,i)$ are $(1,3,5), (1,7,5), (5,7,5), (33,35,2), (33,43,2), (41,43,2)$. The sources for these differences are 49, 53 and 57. Each term on the target side has a positive scale $d_T$, so sign tests apply to its own formal rate even when two scales differ.

The coefficient routine expands each determinant on its six columns by the permutation formula. Duplicate columns give zero. Identity entries and diagonal entries of $-A$ are zero or one. Each nonzero off-diagonal entry contributes its fixed sign and one factor of its positive magnitude. A determinant monomial uses each row and column once, so a bit set of matrix positions records the monomial exactly. Integer coefficients are added for identical monomials, including when two determinants are subtracted. A polynomial whose surviving coefficients have one sign has that strict sign at every realization. An empty sum is zero. A mixed polynomial is allowed either sign or zero.

Move all terms of an identity to one side. For each direction, a strictly opposite term requires a possible term in that direction. An unknown coefficient can contribute either direction only if its input is nonzero. Each such implication is one clause. This rule follows by summing weak inequalities. It admits vanishing rates and vanishing mixed coefficients.

Two further constraints follow from the face equations. For physical $T$ and $S\subsetneq T$, the P-matrix sign property applied to $x_T-x_S$ gives positive growth at $S$ of a species in $T\setminus S$. The full proof is `ProfileAUVWBasis.invader_of_subset`. At a physical face missing species 4 and 5, one of them invades by `ProfileAUVWLocalization.invader_four_or_five`. The generator uses this second result only for mask 13. The correspondence with every original-coordinate formal face and rate, including infeasible faces, is given by `normalized_formal` and `normalized_formalRate`. Row speeds and species abundance scales are strictly positive.

## Why each hypothetical counterexample satisfies its input formula

Give the sign and physicality atoms the values just defined. In the facet and root queries, set the active atoms to the hypothesized vertex set and the edge atoms to the weak edges between these vertices. The successor clauses hold by hypothesis, as do the incoming clauses in the root query. In the facet query choose one actually omitted species. No active face contains it. This construction admits the empty support, pure-loss edges and zero-rate connections.

In the subface and root queries, mark the chosen faces and mark a negative witness exactly when the face is chosen and the absent species has negative growth there. Compensation makes the row clauses true. In the subface query choose the actual outer mask and mark its resident species. The strict-subface and physicality implications then hold for every chosen vertex.

If statement 3 fails, every recorded root has a witness to failure. Either a chosen vertex lies outside it, some chosen required gain is nonpositive, or the weak flag is violated by positive species-2 growth at chosen face 35. Set each failure atom to the corresponding conjunction. The clause for each root contains every one of its possible failure witnesses, so every root clause holds. The atlas rows and flags used here are read from the Lean atlas at generation time.

These assignments show that a counterexample to any statement would satisfy the corresponding Boolean formula. For each of the seven patterns and each of the three statements, `check_localization.py` emits that formula and obtains a refutation. Trimming preserves every premise of every retained resolution step. Lean reconstructs a proof of the empty clause from the retained input clauses. Thus a counterexample cannot exist, which proves the three finite statements in this computer-assisted argument.

## From the finite statements to an actual boundary measure

Apply `ProfileAUVWCoverage.boundary_coverage_of_finite_checks` with the three statements above, after transporting faces and species by the specified permutation. The second statement supplies the relative escape condition. The first supplies a sink inside every proper facet. The third supplies placement in the atlas with the original-coordinate growth signs. Positive row speeds preserve compensation, weak edges, gains and the face-35 flag.

The Lean reduction constructs the proper resident attractors from relative escape, uses the facet sink property in the induction on boundary orbit endpoints, and shows that a chain set either lies in one resident core or meets a two-sided graph of physical cores. Every positive-mass cell has a recurrent point in the sampled set itself. Attraction puts that point in its resident core. Saturation with two distinct positive-mass faces forces a third, excluding the single-core case. These facts apply to an arbitrary invariant probability carried by the interval hull, including probabilities spread across several resident cores.

## Replay

From a fresh checkout with the repository's pinned toolchain and dependencies, the following commands check the theorem, then audit the transitive axioms of every project declaration.

```sh
lake build
lake env lean Maths/Audit.lean
python scripts/check_sources.py
```

From this directory, run `python verify_atlas.py` with Python 3.10 or newer to compare all seven lists against the frozen scanner output. The check reconstructs each canonical permutation, closes each cycle under intersections with compatible cycles, and compares the resulting faces, strict gains and weak flag in scanner order.

Use CaDiCaL with text LRAT support and the project's pinned Lean 4.34.1 with mathlib on `LEAN_PATH`. The following command regenerates all 21 formulas, trims the proofs and type-checks each empty-clause proof. Supply paths to the two executables where needed.

```text
python check_localization.py --solver cadical --lean lean --output PATH_TO_SCRATCH_DIRECTORY
```

| Pattern | Facet inputs / proof steps | Subface inputs / proof steps | Root inputs / proof steps |
|---|---:|---:|---:|
| uw | 12,658 / 6,219 | 6,533 / 3,306 | 10,295 / 5,069 |
| vw | 10,903 / 5,306 | 6,723 / 7,175 | 9,924 / 5,666 |
| uvw | 12,200 / 7,558 | 6,746 / 5,055 | 10,557 / 5,094 |
| w | 10,891 / 5,324 | 6,458 / 4,105 | 9,346 / 4,907 |
| u | 12,877 / 8,769 | 6,587 / 4,651 | 8,475 / 5,070 |
| v | 11,457 / 6,363 | 6,297 / 3,134 | 10,050 / 5,759 |
| uv | 12,065 / 5,779 | 6,210 / 4,093 | 9,665 / 5,319 |

The counts depend on the solver's proof choice. At the three-pattern checkpoint, a second Windows run with CaDiCaL 2.1.2 reproduced the original 27 archived files byte for byte. The standalone axiom report for those nine propositional refutations contained only `propext`.

For the eight-pattern theorem, Lean 4.34.1 rebuilt all 50 affected modules using the previous clean build for unchanged dependencies. The project-wide audit checked 54,470 declarations, including 46,861 theorems, and found only `propext`, `Classical.choice` and `Quot.sound`. The source guard passed for all 634 Lean sources. A second CaDiCaL 2.1.2 run reproduced the 36 new certificate files byte for byte.

The archived certificates include the trimmed DIMACS input, LRAT proof and a rule identifier for each input clause. During a project build, `ProfileAUVWCheckedCNF` reconstructs the clause from that rule, proves that the rule implies the archived clause, and composes the result with the LRAT refutation. The solver and Python are required only for regeneration. The packed table in `ProfileAUVWSignTable` is verified against the sparse determinant expansion and the six differences of determinants. [Clause definitions](../../../../Maths/SixSpeciesClassification/ProfileAUVWClauses.lean) · [Coefficient identities](../../../../Maths/SixSpeciesClassification/ProfileAUVWSignedBasis.lean)
