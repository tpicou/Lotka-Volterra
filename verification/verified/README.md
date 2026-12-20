# Lean verification for Papers 1–5

All five targets compiled with zero warnings and passed kernel replay by 20 December 2026. [Proof revision `e96d54a685e62f3bbcd4cf03a542768bf6458aaa`](https://github.com/tpicou/Lotka-Volterra/tree/e96d54a685e62f3bbcd4cf03a542768bf6458aaa) fixes the proof sources and classification checker. The environment used Lean 4.34.1 on Windows, the [pinned Lake dependencies](../../lake-manifest.json) and one Lean thread per process. The compiler used `-DautoImplicit=false -DwarningAsError=true`.

| Target | Modules replayed | What the records cover |
| --- | ---: | --- |
| [1. Four-motif counterexample](../../research/counterexample/LEAN.md) | [20](paper-1/kernel.txt) | [Source and object digests](paper-1/sources.tsv), [four witness axiom reports](paper-1/axioms.txt) and [exact arithmetic](paper-1/arithmetic.txt) |
| [2. Six-species classification](../README.md) | [2,890](classification/build.tsv) | [Final assembly](classification/final-assembly.txt), [four readers](classification/readers.txt), 537,348 declarations and 480,186 theorems |
| [3. Unbounded obstructions](../../research/lotka-volterra-obstructions/#replay) | [63](paper-3/build-and-replay.txt) | [Source digests](paper-3/sources.json), 1,002 declarations, 772 theorems and [arithmetic checks](paper-3/arithmetic.txt) |
| [4. Species elimination](../../research/lotka-volterra-species-elimination/#replay) | [63](../elimination/paper-4/kernel.txt) | [2,466 declarations and 1,528 theorems](../elimination/paper-4/audit.txt), plus a reader |
| [5. Surviving weights](../../research/lotka-volterra-surviving-weights/#replay) | [71](../elimination/paper-5/kernel.txt) | [2,699 declarations and 1,689 theorems](../elimination/paper-5/audit.txt), plus a reader |
| [Default project](../../scripts/check.sh) | [756](default/kernel.txt) | [Build records](default/build.tsv), [negative controls](default/negative.txt), 60,707 declarations and 51,633 theorems |

The separate [Lean classifier](../../classifier/) links the decision on strings to the theorem of Paper 2. Its [evidence](../../classifier/evidence/results.json) covers parsing, the three ecological equivalences and 140 regression cases. Execution uses the Lean interpreter and assumes correct I/O and runtime behavior.

The 63 modules of Paper 3 produce 115 replay lines. Lean replays 52 descendants a second time when the checker requests the module prefix. The checker requires the exact multiplicity of every name.

Targets share dependencies. Each audit checks transitive dependencies against `propext`, `Classical.choice` and `Quot.sound`. Paper 1 also falls within the default project audit. The classification theorem covers the signed-graph criterion. The [numerical census](../../research/six-species-classification/census.md) has its own reproduction procedure.

## Check the saved results

From the full repository root with Python 3.12, run the following commands. The last step uses pypdf for the printed tables and link targets.

~~~sh
python -B scripts/check_definition_lock.py
python -B scripts/check_obstruction_status.py
python -B scripts/check_sources.py --self-test
python -B scripts/check_sources.py
python -B verification/install_inputs.py --check-source
python -B verification/check_records.py
python -B verification/elimination/check.py --pdf
~~~

The [offline checker](../check_records.py) validates [file hashes](SHA256SUMS), reconstructs the 2,890 classification receipts from the [graph](classification/graph.json), [build identity](classification/identity.json) and module table, and checks both classification reports. It also checks the default records, separate paper replays and agreement of the two elimination projects. It needs no large archives. To recompile and run the kernel, follow the individual guides above. The [classification guide](../README.md) covers installation of the 15 original input archives, resource requirements and recovery.

## How the earlier statements were checked

The [48-module comparison](comparison/comparison.txt) covered 1,090 public declarations. Lean matched 1,071 types directly and one by definitional equality. The kernel checked the 18 earlier statements under their original binders by applying the revised helpers. The [omission list](comparison/omissions.txt) identifies 19 unused parameters. Source callers passing an omitted argument explicitly may need updating. All 428 compared definition bodies matched. The [comparator](comparison/CompareEdits.lean) checks each module's local copy of a [shared theorem](comparison/shared-lemma.txt). It takes a candidate library and a tab-separated inventory of module names and original object paths.

Three further helpers dropped an unused compactness instance. The [Dynamics](comparison/Dynamics/passed.json) and [Chain](comparison/Chain/passed.json) checks proved the original statements and replayed those proofs. All 41 declarations in those two comparisons retained their axiom sets. Each saved record identifies the parent used for that comparison. Its source and object hashes bind the result to the final module table.

## Why the classification count changed by one

The [original release audit](classification/reference.txt.gz) counted 537,349 declarations and 480,187 theorems. Removing two unused simplifier arguments in [PerturbedBox.rate_eq](../../Maths/SixSpeciesClassification/PerturbedBox.lean) removed an unused generated reverse `mul_assoc` rule. Lean renumbered the retained reverse `Finset.mul_sum` rule from `_simp_1_5` to `_simp_1_4`. Its compiled type and proof are identical. The public theorem's proof agrees after renaming that single reference in memory. See the [comparison program](comparison/InspectRate.lean) and [compiled results](comparison/types.txt).

The [reader](../readers.py) derives the expected inventory from the original report using only this correspondence. It checks every theorem in the [new report](classification/audit.txt.gz) under its emitted name and compares the complete mapping to transitive axiom lists. [Ten negative controls](comparison/controls.txt) include a new dependency on an otherwise permitted axiom. The [final comparison](comparison/checks.txt) records the two receipt digests. Only the revision-bound run identifier changed when the reader correction was applied. Both reader runs emitted byte-identical reports.
