# Papers 1 and 3 — shared translation review

The 40 Paper 1 results, four additional graph results, 34 Paper 3 results and the additional outgoing classification give **79 distinct named theorems**. The supplementary runs remain separate from the frozen list. All 79 pass the shared dependency and change checks below. These checks support a reading of the particular translations. They do not prove a general preservation theorem for the translator, equivalence of the two foundations, or any unverified result from another paper.

For each root, the set of translated declaration records reached through its type and definitions is **exactly** the set recovered from the printed AnTT statement by a second walk at the same level. Every recorded change and applicable override reaches the same named results on the Lean and translated sides. This agreement holds both for the type and definition walk and for the walk that also follows theorem proofs. No override, changed arithmetic certificate, or generated arithmetic twin enters any of the 79 type and definition walks.

| Group | Roots | Lean dump declarations | Drafts reached / all | Draft records per type walk | Recorded changes | Native function twins with their own equality / total |
|---|---:|---:|---:|---:|---:|---:|
| Paper 1 | 40 | 45,433 | 39,270 / 39,304 | 59–2,174 | 35 | 136 / 138 |
| Graph supplement | 4 | 2,211 | 1,795 / 1,795 | 175–231 | 2 | 41 / 43 |
| Paper 3 | 34 | 47,135 | 40,584 / 40,621 | 89–2,539 | 35 | 105 / 105 |
| Outgoing supplement | 1 | 45,087 | 38,650 / 38,684 | 2,282 | 35 | 105 / 105 |

The additional all-draft checks include the 34, 0, 37 and 34 records outside the named closures. The graph checks both covered all 1,795 declarations and 6,385 items per kernel. The three other all-draft checks covered 48,404, 49,802 and 47,589 items per kernel, respectively. A record can generate several items. Counts across runs overlap.

## What the walks test

* The raw Lean 4.35 dump walk decodes declaration metadata, types, value segments, projection structures, constructors and recursor rules. It includes structural references. Its full axiom set agrees exactly with the Lean audit for each name. It precedes the translator's overrides. Comparison with the original Lean 4.34.1 statements is a separate check.
* The draft walk resolves names and aliases against modules, including declarations sharing one record. It records the imported symbols at the base and standard-library boundary. The full walk follows both `uses` and `term_uses`. The type walk omits theorem proof fields in the dump and follows `uses` alone in the draft. Both retain definition bodies, including any proof fields, instances, casts, order laws, codes or implicit arguments there. Reachability says nothing about which branch runs at a particular argument.
* The display walk starts at the final signature printed by `antt-core --show`, resolves quoted global names through displayed types and definitions, and links constructors to their data declarations. For the type comparison it skips body lines of translated theorems, including their separately printed unfoldings. It resolves the resulting module-qualified names to the same draft slots, with all aliases included. The full printed walk also follows the visible proof lines. It reproduces the displayed set. Every displayed draft slot belongs to the corresponding full draft closure. The fully printed set can be smaller than that closure. The kernel's final assumption and item counts include proof dependencies that may have no displayed declaration.
* SHA-256 pins bind the actual dumps, drafts, base sources, statement files, audits, named manifests and separate all-draft reviews. Each walk also records a digest of its assignments. These checks compare membership and the identified affected declarations. They do not identify every generated or inlined helper one-to-one across the two languages, or independently type-check terms.

## The changed bodies

The two primary ledgers and the outgoing ledger have the same set of 35 rows, even though their ordering differs. All 35 linked draft records, including complete stored signatures, bodies and import lists, agree exactly with the pinned Paper 1 reference. The graph ledger has just the first two rows of the following table, with the same records. There are no rows reporting a changed theorem statement or an altered Lotka–Volterra definition. Each cell gives the number of roots that reach the named change through the **type walk / full walk**. Counts in different rows may overlap.

| Changed body | Paper 1 | Graph | Paper 3 | Outgoing |
|---|---:|---:|---:|---:|
| `Fin.induction.go._f` via the emitted parent | 38 / 38 | 4 / 4 | 26 / 34 | 1 / 1 |
| `instDecidableEqRat.decEq` | 33 / 34 | 0 / 1 | 31 / 31 | 1 / 1 |
| `Fin.snoc` | 0 / 19 | — | 0 / 24 | 0 / 1 |
| Private `invertibleOfMul.match_1` | 0 / 28 | — | 0 / 28 | 0 / 1 |
| Any of the 31 arithmetic certificates | 0 / 33 | — | 0 / 32 | 0 / 1 |

The idle-cast pass in `decast.rs` can remove a transport whose endpoints compare by soft conversion, or reduce a computing no-confusion application. It checks the replacement at its required type. The four rows report body changes, and none reports replacement of a case analysis or a statement. A report of an idle cast does not mean all casts disappear.

* **Finite induction.** In each raw dump the parent `Fin.induction.go` uses `Nat.brecOn` and actually references the changed helper. The helper uses `Eq.mpr` and the finite zero and successor equations. There is no separate helper draft. The translated parent eliminates the natural index. At zero its first projection returns the supplied base case. At successor it calls the supplied step on the predecessor with its bound and the previous first projection applied to the weaker bound. The second projection carries the earlier recursion data. The final first projection is applied to the input bound. The finite value and its predecessor are preserved, and the bound witnesses do not add an index. The table links the parent explicitly and does not count a separate helper check.
* **Rational equality.** The rational record has an integer numerator, natural denominator, proof of a nonzero denominator and coprimality with the absolute numerator. The decision procedure compares the two numerators and the two denominators. Unequal projections rule out equality. For equal projections the remaining fields are proofs and the record is reconstructed by transport. The returned decision is still indexed by equality of the original rationals. In the graph run this record is used in the proof closure only for `absent_rates_nonzero`, and is absent from all four printed statement files. Its complete draft agrees with the larger runs and both graph checks covered it.
* **Appending to a finite tuple.** For index value below `n`, the body takes the existing tuple at the restricted index. Otherwise the bound below `n+1` forces the last index. The latter branch retains a transport of the new value along the last-index equality. The translated `Fin.snoc_castSucc` and `Fin.snoc_last` are available in the larger checks.
* **Invertibility matcher.** The private normalization helper opens an invertibility witness and transports the motive along the multiplicative equality. Its branch receives the inverse and both inverse laws. The result still concerns the original product and the two-sided inverse.

## What changed outside the change ledger

The 26 base files are byte-identical across all four groups. The `NAMES.tsv` table has 367 rows for 267 Lean names, including 281 main entries and separate coding, field, native and computational rules. Universe-specific copies, aliases and re-exports make a simple name count insufficient. The hand-written base is an additional part of the interpretation.

* Propositions are represented by `Ω`, a Boolean truth value, and `El` gives its proofs. The encoding uses excluded middle on propositional truncation. The base supplies introduction and elimination maps, proof irrelevance, propositional extensionality via the two truth values, and equality by paths. A visible existential in a theorem uses a truncated dependent pair. It asserts existence without exporting a program that computes the witness. This applies in particular to the **one** real shift shared by all times in the outgoing theorem.
* `Coded` provides an embedding into iterative sets and ensures the carrier is a set. Universe-level quantification uses coded types. The set quotient uses the given relation with `El` on its values and the standard quotient soundness and lift rules. For propositions, the special quotient uses proof irrelevance. Product projections keep their order. The ordering records use the supplied strict or non-strict field, with the arguments reversed for greater-than comparisons.
* The actual drafts represent integers by a natural or a negative successor, rationals by the reduced record above and real numbers by the rational Cauchy completion. In the three runs using reals the checked source walk follows the wrappers for zero, one, addition, multiplication, negation and inverse to the corresponding completion operations. Strict order lifts the rational Cauchy sequence comparison to the quotient. Non-strict order is strict order or equality. The graph supplement uses rationals. Statements about a separately ported library's alternative real or rational bodies do not describe these particular records.

The override source `TrOv.lean` lists 19 replacements. Exactly four targets occur in each raw dump and each corresponding draft. None of the 32 entries of the separate repair list occurs in these dumps. The three natural-number theorems retain the tests `0 < y` and `y ≤ x` for taking a subtraction step in division and remainder, and the strict remainder bound assumes a positive divisor. Division by zero returns zero, and the remainder at zero returns the dividend. The four placeholder names in the override source map to proved base declarations `div_steps`, `mod_steps`, `mod_below` and `drop_proof`. They contribute no extra kernel axioms. The fourth replacement, `UInt32.size`, uses `2 ^ 32`. The original dump has the two-word literal 4,294,967,296. All four assignments are confined to full proof paths, with precise membership in [changes.tsv](changes.tsv).

## Arithmetic and choice

The 31 certificate bodies belong to integer, linear or ring normalization. They evaluate over native versions of functions. The drafts directly use 26 distinct such functions in these bodies. Each has a separately checked equality declaration referring to the ordinary and native versions. The base supplies paths for addition, subtraction, multiplication, power, both shifts, equality and less-than-or-equal comparisons. Addition and multiplication use the reversed primitive operand order in these paths. Division and remainder use native operations directly and are governed by the preceding lemmas. No conclusion here requires the altered bodies to be definitionally equal to Lean's originals.

In each of the Paper 1 checks, `Nat.decidableBallLT._f.nat` feeds only `Nat.decidableBallLT.nat`, which feeds only `Nat.decidableForallFin.nat`. The first two lack standalone equality drafts. The latter has a checked equality with the original decision function for universal quantification over `Fin n`. In both runs all eight graph-specific twins also have checked equality declarations, covering membership, the point table, the point and rate functions, both decision procedures and both lists. The main Paper 1 run additionally has a twin equality for the walk check. None of these native versions enters the type walks.

| Group | `eps` reached in type walk | `eps` visible anywhere in display | `eps` reported by kernel |
|---|---:|---:|---:|
| Paper 1 | 29 | 37 | 39 |
| Graph supplement | 0 | 4 | 4 |
| Paper 3 | 30 | 32 | 34 |
| Outgoing supplement | 1 | 1 | 1 |

The one exception is `Maths.Counterexample.negative_diagonal`, whose Lean report contains only `propext` and whose AnTT report contains only `lem`. All other roots have Lean's `propext`, `Classical.choice`, `Quot.sound` and AnTT's `lem`, `ml.Base.Choice.eps` in the respective reports. The full raw Lean dependency walk and draft import of `Classical-choice` agree with this split. For Paper 1's `avoids_motifs` and `cycle_product_and_count` and Paper 3's `Family.negative_diagonal` and `Family.strongly_connected`, the kernel reports epsilon despite its absence from the visible declarations. The kernel report governs the assumption list.

Each full cache also includes `Prim.Axiom.ac`. No named theorem lists it directly. The separate `eps_exists` proof in each group has 256 supporting items, no native answers, and precisely `lem` and `ac`. It establishes mere existence of a choice function at each level for coded types. The base declares a particular such function as `eps`. The existence check does not remove this axiom from the named results. Both AnTT checks rely on the native-natural extension, including its numeral evaluation. Their agreement does not independently verify the native arithmetic implementation or establish consistency. The original Lean and AnTT assumption reports must both be retained.

## Evidence and reproduction

[Named results](named.tsv) gives one row per root, including the exact checked signature line digest and separate counts for each walk. [Changes and overrides](changes.tsv) uses the one-based indices in the named table, local to each run. [Imported symbols](imports.tsv) gives the direct boundary symbols reached transitively from each root. A blank mapping line means no exact, non-field pair of import module and symbol in the table. Helper names and aliases occur here too.

The four JSON records contain the input pins, raw selected terms by segment digest, emitted row digests, signatures by digest, membership masks, and complete assignment and graph digests. For each pair of masks, bit zero is the first name in the group's `order` array. The first mask is the type walk. The second includes proofs, limited in the printed case to what is visible.

See the [replay guide](../README.md) for the pinned tools and commands. The four records are [Paper 1](paper1.json), [graph](graph.json), [Paper 3](paper3.json) and [outgoing](outgoing.json).
