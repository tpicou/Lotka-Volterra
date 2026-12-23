# Paper 1 · Six-species counterexample

The [paper](../../../research/counterexample/paper.pdf) gives an explicit system. A positive equilibrium coexists with a boundary cycle attracting an open set of positive starts. The [claim map](claims.md) identifies the exact results for the signs, equilibrium, connecting orbits, attraction and failure of qualitative permanence. The [mathematical review](review.md) explains the quantifiers and how the actual checked statements imply the claims.

The [original replay](../../verified/paper-1/) checked the 20 modules of the permanence target. The original default audit also covered `Orbit` and `InvasionGraph`. Their union gives the 22 project modules in the first query. Both named checks and both full translation checks below passed with zero refusals and omissions. The item count is per kernel. The runs overlap.

| Selection | Named results | Declarations reached | Items | All emitted declarations | Items |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Main list](main/roots.txt) | 40 | [39,270](main/named-verdict.txt) | 48,370 | [39,304](main/all-verdict.txt) | 48,404 |
| [Additional graph lemmas](graph/roots.txt) | 4 | [1,795](graph/named-verdict.txt) | 6,385 | [1,795](graph/all-verdict.txt) | 6,385 |

The graph is supplementary. The first list includes its two counts, the real equilibrium and edge characterizations, full-face infeasibility and acyclicity. The second list checks membership in each list, absence of duplicates and nonzero invasion rates for **absent** species on the specified face. The [proof notes](../../../research/counterexample/PROOF.md) now state this qualification explicitly. Resident growth is zero at equilibrium. The additional graph statements do not enter the dynamical argument.

Compare [the original Lean query](main/lean-4.34.1.txt) with [its compatibility output](main/lean-4.35.0.txt), then inspect the [checked statements](main/results.json) and [supplement](graph/results.json). The [shared review](../shared/) covers native arithmetic, classical assumptions and translator changes. The published statement correspondence is a mathematical review of these results. [Reproduction](../README.md) · [Independent rational checks](../../../research/counterexample/verify.py)

The review cites the [manuscript baseline](https://github.com/tpicou/Lotka-Volterra/tree/44297d98a44374d6ab80a68d6a82be32d1ecd35e). The manuscript adds the AnTT check alongside the Lean proof in the introduction and gives its scope in the verification section. The mathematical argument and theorem statements are unchanged.
