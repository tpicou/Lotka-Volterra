# Verification of the two elimination papers

The zero-warning builds in the full project matched the [standalone project](../../research/lotka-volterra-elimination/) on every Lean source, object hash, reader and audit result. The two layouts contain identical manuscripts. The [proof revision](https://github.com/tpicou/Lotka-Volterra/tree/e96d54a685e62f3bbcd4cf03a542768bf6458aaa/research/lotka-volterra-elimination) contains the same Lean files, readers, examples and pinned dependencies used here. The manuscripts were refreshed on 20 December 2026.

| Paper | Project modules replayed | Modules inspected by axiom audit | Declarations | Theorems | Reader reports | Lean warnings |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [5](paper-5/) | 71 | 69 | 2,699 | 1,689 | 14 | 0 |
| [4](paper-4/) | 63 | 61 | 2,466 | 1,528 | 11 | 0 |

## Build and replay

Each paper used a separate project output directory, starting empty, with the external libraries from the pinned [Lake manifest](../../lake-manifest.json). Lean 4.34.1 compiled modules in import order with `-DautoImplicit=false -DwarningAsError=true`. After the last helper edit, the edited module and all its transitive dependents were rebuilt in both graphs. Independent modules from the clean builds were retained with their source and object hashes checked. No project objects from the root classification or the previous release were imported.

The two audits inspect declarations by originating module, including private proofs. The audit command and the import-only entry point account for the two additional modules in each kernel replay. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Lean's `leanchecker -v Maths` replayed the exact project module list for each target. The two reader files were compiled and replayed separately. Imported external libraries are trusted at their pinned revisions.

Each directory records source and object SHA-256 digests and diagnostic counts in `build.tsv`, compiler output, the axiom audit, kernel coverage, reader axioms and replay, and example output. Object digests describe this run and may differ across platforms. The Lean checks cover the formal statements. Interpreting those statements in the articles, comparing the JSON inputs and checking the PDFs are separate steps.

## Compatibility with the earlier proofs

[Compare.lean](Compare.lean) compares the two project environments loaded through each reader. The reference objects matched the hashes in the [earlier two-paper record](https://github.com/tpicou/Lotka-Volterra/tree/lv-elimination-v1/verification/elimination). The comparison covers named project and reader declarations except private and compiler-internal names. The separate axiom audit includes private proofs.

| Reader | Identical types | Other definitionally equal types | Earlier statements proved from revised helpers | Definition bodies matched | Failures |
| --- | ---: | ---: | ---: | ---: | ---: |
| [ReadFive](paper-5/compatibility.txt) | 1,760 | 1 | 18 | 804 | 0 |
| [ReadFour](paper-4/compatibility.txt) | 1,582 | 1 | 18 | 724 | 0 |

The same 18 helpers occur in both targets. They no longer require certain unused hypotheses or type class instances. The comparison applies the revised theorem under the earlier binders and checks the resulting term against the previous type with Lean's kernel. A caller explicitly passing a removed argument may need to change. This test concerns the mathematical statements. It does not guarantee source compatibility for arbitrary external callers.

To repeat this optional comparison, first build the corresponding target separately in each revision. Compile the reader in each environment with `lake env lean --root=FOLDER -o OUT/ReadFive.olean FOLDER/ReadFive.lean`, substituting the paper directory and a distinct output directory for each revision. From the new project, supply absolute paths to the two build library directories (each containing `Maths/`) and to the two reader output directories. For paper 4 use `ReadFour` throughout.

~~~sh
lake env lean -DwarningAsError=true --run verification/elimination/Compare.lean ReadFive OLD_LIB OLD_READER NEW_LIB NEW_READER
~~~

## Repeat the checks

From the [repository root](../../), follow the [paper 5 instructions](../../research/lotka-volterra-surviving-weights/) or [paper 4 instructions](../../research/lotka-volterra-species-elimination/). Use a fresh copy for each target. To check the records with Python 3.10 or later, run the following commands there.

~~~sh
python -B scripts/check_sources.py --self-test
python -B scripts/check_sources.py
python -B verification/elimination/check.py
python -B verification/elimination/check.py --pdf
~~~

The last command also requires pypdf. It compares the printed examples against Lean data and checks the repository paths and proof revisions in the PDFs. The [hash manifest](SHA256SUMS) covers the records, scripts, inputs, project configuration and manuscript files. The build tables authenticate each Lean source. These file checks can be run offline and do not repeat the kernel replay.
