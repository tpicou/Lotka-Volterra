# Species elimination in Lotka–Volterra systems

These papers study whether the same persistence weights work before and after a Schur deletion at original speed. The proofs share a common permanence predicate. The example using model **2088412** connects the two results.

| Paper | Manuscript and proof guide | Kernel replay | Lean warnings |
| --- | --- | --- | --- |
| 5. Which persistence weights survive species elimination? | [PDF](research/lotka-volterra-surviving-weights/paper.pdf) · [Decision theorem and examples](research/lotka-volterra-surviving-weights/) | [71 modules](verification/elimination/paper-5/kernel.txt) | 0 |
| 4. When species elimination preserves persistence in Lotka–Volterra systems | [PDF](research/lotka-volterra-species-elimination/paper.pdf) · [Cycle theorem and table](research/lotka-volterra-species-elimination/) | [63 modules](verification/elimination/paper-4/kernel.txt) | 0 |

## Reproduce the results

Work from this directory in a fresh checkout for each paper. Follow the commands in the corresponding proof guide. Each replay requires exactly the modules imported by that paper. A build of both targets in one directory contains 77 distinct modules and fails that single-paper check. The package uses Lean 4.34.1, pinned dependencies and warnings as errors. No classification archives are required.

To check the [recorded results](verification/elimination/) without compiling Lean, use Python 3.10 or newer and run `python -B verification/elimination/check.py`. Include `--pdf` with pypdf installed for the printed tables and proof links.

## Version and scope

The manuscripts point to [the exact proof sources](https://github.com/tpicou/Lotka-Volterra/tree/b56ccca892c34df37ccaa2bd86cb9f6a51c44226/research/lotka-volterra-elimination). This standalone project isolates the warning fixes from the source hashes of the [published six-species classification](https://github.com/tpicou/Lotka-Volterra/releases/tag/six-species-v1). The [previous two-paper release](https://github.com/tpicou/Lotka-Volterra/tree/lv-elimination-v1) remains available. The mathematical text and data are unchanged. The current PDFs link to the standalone proof sources.

[Code license](LICENSE-MIT.txt) · [Manuscript license](LICENSE-CC-BY-4.0.txt) · [Apache 2.0 license](verification/LICENSE-Apache-2.0.txt)
