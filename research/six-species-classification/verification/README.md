# Historical Lean and census verification

The records below cover the standalone witness and the classification work at `f799b72` and `2f26a16`. For the full equivalence and edge deletion, use the [current proof map](../verification-review.md) and [classification build and replay](../../../verification/README.md). The two audits below predate that proof.

The standalone manuscript cites proof revision `f799b72c9f1ca72885f29108ef0e32b34d27f38e`. The table records full-project Lake builds and transitive axiom audits on Windows with Lean 4.34.1 and the repository's pinned mathlib. Each build began with a clean detached Git working tree. The full builds reused Lake artifacts from earlier successful builds. The new Lean modules were compiled, and Lean's kernel replayed both. The standalone counterexample was also rebuilt at `2f26a16` from an empty project build directory with pinned dependencies already available. Its proof sources were identical at both revisions.

| Proof revision | Lake jobs | Project declarations audited | Of which theorems | Transcripts |
| --- | ---: | ---: | ---: | --- |
| [`f799b72c9f1ca72885f29108ef0e32b34d27f38e`](https://github.com/tpicou/Lotka-Volterra/tree/f799b72c9f1ca72885f29108ef0e32b34d27f38e) | 4,305 | 60,574 | 51,574 | [Full axiom output](f799b72/axioms.txt.gz) · [Definitions, hypotheses and selected theorem axioms](f799b72/statements.txt) |
| [`2f26a1680377314ef81a53f1c3be9dc475e26c92`](https://github.com/tpicou/Lotka-Volterra/tree/2f26a1680377314ef81a53f1c3be9dc475e26c92) | 4,303 | 60,570 | 51,570 | [Full axiom output](2f26a16/axioms.txt.gz) · [Definitions, hypotheses and selected theorem axioms](2f26a16/statements.txt) |

The audit traversed dependencies of every project declaration and accepted only `propext`, `Classical.choice` and `Quot.sound`. The final lines of its two transcripts read as follows, in table order.

```text
AUDIT PASSED: 60574 declarations, including 51574 theorem declarations; standard axioms only.
AUDIT PASSED: 60570 declarations, including 51570 theorem declarations; standard axioms only.
```

The SHA-256 digests of the **decompressed** stdout transcripts are `a1704d76b5ed5fc5fc96f3f211e7367ac48a5e4665dfd61c5e082865c0939d8a` and `480c537d8f109e0036fdc1ca0bb971f837ea6dc30cabee98a91602ea65a65927`, respectively. Both compressed files preserve the original bytes. Declaration order and line endings can differ across environments.

## Reproduction

From the repository root at the chosen proof commit, with the pinned dependencies installed, run the following.

```sh
lake build
lake env lean Maths/Audit.lean
python3 scripts/check_sources.py
python3 scripts/check_definition_lock.py
python3 scripts/check_obstruction_status.py
```

For the two new proof modules at `f799b72`, run `lake env leanchecker -v Maths.SixSpeciesClassification.ReciprocalFailure Maths.SixSpeciesClassification.InvasionOrderWeights`. For the counterexample alone, run `lake build Maths.Counterexample.Permanence`, then `lake env leanchecker -v Maths.Counterexample.Counterexample Maths.Counterexample.Permanence` and `python3 research/counterexample/verify.py --details`. The independent rational checker verified the positive equilibrium, invasion rates, characteristic margins and all 2,880 motif injections. At `f799b72`, the source guard covered 753 Lean files and the definition lock checked 42 entries in 10 files.

## Census and theorem scope

At both proof commits, the C# census and its separate cycle-count program were built from source. The census regenerated both published tables, including all rows for the six individual component sizes. The separate count gave 72,871,871 cycle-admissible six-species classes. The Python orbit checker checked the strong export for admissibility, signed containment, unique orbits and labelled multiplicities. It found 1,150,979 strongly connected six-species orbits with 813,938,652 labellings. Of those orbits, 159,361 contain a catalogue entry. The strong export's SHA-256 is `b8f1d002f9112c55c778c05edaadf7cb4513835aa78729695a7826ce71dba94e`. [Census commands](../census.md) · [Orbit checker](../check_catalogue_export.py) · [Checker output at the cited revision](f799b72/census-checks.txt)

The census gives 26,718,183 positive-certificate classes with largest strong component of size one or two and 39,354,259 with largest component of size three or four. At those commits the Lean equivalence applied to a topological ordering with blocks of size at most two. For larger blocks the ordered-invasion theorem had a realization-dependent hypothesis. The census checked different assertions from the dynamical theorems audited above. [Both implications and 49-row ledger](../permanence-review.md) · [Size-specific proofs and Jansen weights](../block-and-sweep-review.md)
