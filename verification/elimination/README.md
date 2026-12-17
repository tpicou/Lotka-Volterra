# Lean verification for the species elimination papers

[Paper 5 and proof map](../../research/lotka-volterra-surviving-weights/) · [Paper 4 and proof map](../../research/lotka-volterra-species-elimination/) · [Proof revision f752ed0e](https://github.com/tpicou/Lotka-Volterra/commit/f752ed0e08d5e8eb73233a323932081915c2b56b)

On 17 December 2026 both paper targets compiled from empty, separate project object directories. Lean’s kernel replayed every project module in each import graph. It also replayed one additional reader file per paper. The two graphs share dependencies and together contain 77 distinct project modules.

| Paper | Kernel replay | Modules with audited declarations | Declarations | Theorems | Reader reports | Compiler warnings |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [5. Surviving weights](paper-5/) | 71 | 69 | 2,699 | 1,689 | 14 | 57 |
| [4. Species elimination](paper-4/) | 63 | 61 | 2,466 | 1,528 | 11 | 56 |

The audit and the import root contribute no mathematical declarations. The audit inspects project constants by originating module, including private proofs, and allows only `propext`, `Classical.choice` and `Quot.sound`. The reader files check the statements listed in the proof maps. The warnings all occur in sources unchanged from the previous public revision. The compiler records include these warnings.

The original tagged summary counted a follow-up hint as one extra warning in each build. The current checker counts only Lean diagnostic headers and compares the result with each module's build record. The raw logs and proof sources are unchanged. Across both runs, 55 distinct diagnostics include seven deprecation warnings. The rest are linter suggestions about tactics, variables and style.

## Reproduce the mathematical checks

Use a separate checkout for each paper, with Elan and Python 3.10 or later. Follow the [paper 5 commands](../../research/lotka-volterra-surviving-weights/#replay) or [paper 4 commands](../../research/lotka-volterra-species-elimination/#replay). The paper targets include all project dependencies. Neither requires the classification release archives. The kernel tool checks the exact project module set, so a combined build in the same directory will have extra modules.

The recorded run used Lean 4.34.1 for Windows, commit `5045d0056413266e57c625dcd7c365b10e377c52`, and Python 3.12.14. A local driver invoked Lean with `-DautoImplicit=false` in import order, using only each paper’s own output directory and the external libraries at the [pinned package revisions](../../lake-manifest.json). It reused external dependency caches, including mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. It checked source hashes, imported object hashes and compiler status, rebuilding changed inputs and their dependents before replay. The replay used `leanchecker -v Maths` and separate checks of the reader modules. The portable commands use Lake to prepare the same environment.

## Inspect the saved run

Run these commands at the root of the manuscript release. The first compares the source hashes, build records, audited statement names, axioms and exact replay coverage. The second also reads the two PDF tables and checks their pinned repository paths. It uses pypdf, tested with 6.21.4. Neither command reruns the kernel.

~~~sh
python -B verification/elimination/check.py
python -B verification/elimination/check.py --pdf
~~~

Each folder includes the per-module SHA-256 digests and compiler exit codes in `build.tsv`, the nonempty compiler output in `compiler.txt`, the axiom audit in `audit.txt`, module replay in `kernel.txt`, reader output in `statements.txt` and `reader.txt`, and the separate example run in `examples.txt`. Object hashes identify this build and can depend on the platform. The [file manifest](SHA256SUMS) includes the two PDFs, Typst sources, proof readers, examples, inputs, checks and records. The manuscripts were rendered with Typst 0.15.2.

## Scope

Paper 5 links the rational decision to a real certificate and, with the stated dynamical hypotheses, to selective persistence. The worked example constructs its own reduced box flow. The arbitrary-block test takes prescribed weights. The executable weight search handles one pivot at a time. Paper 4 links all seven sets of real equilibrium tests to rational certificates, both ordered cycles, their positive basins and failure of whole-system permanence. Its support counts and attained lift minima are Lean results.

The trusted base includes Lean’s kernel, its standard axioms and the pinned external libraries. This is a replay by Lean itself. The comparison with external JSON, PDF extraction, prose, historical claims and identification of mathematical intent are separate from the formal proofs.
