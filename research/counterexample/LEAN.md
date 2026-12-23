# Lean verification of the six-species counterexample

The entry point is `Maths.Counterexample.six_species_counterexample`. Its statement has no hypotheses. It refers to the six-species integer matrix, intrinsic growth vector, four explicit equilibria, four constructed orbits, and global flow defined in this repository. The theorem proves the signed-cycle conditions, exclusion of all four motifs, a strictly positive equilibrium, asymptotic stability of the boundary cycle in the full nonnegative orthant, and failure of both permanence and qualitative permanence. [Final statement and definitions](../../Maths/Counterexample/Counterexample.lean)

The theorem `open_basin_with_species_approaching_zero` gives an open neighborhood of the cycle containing strictly positive states. For every initial state in that neighborhood the minimum of the six population densities tends to zero. The permanence definition quantifies over every positive initial condition and all six species. Qualitative permanence additionally quantifies over every real matrix with the same signs and every growth vector admitting a strictly positive equilibrium. The concrete flow is defined for all forward times and preserves the initial support. [Global flow](../../Maths/Counterexample/GlobalFlow.lean) · [Support preservation](../../Maths/Counterexample/Trajectories.lean)

## How Lean proves attraction

| Claim | Proof in the checked sources |
|---|---|
| The coefficients and graph are those of the written example. | `growth_matrix` identifies the coordinate formulas with the displayed matrix. `cycle_product_and_count` covers arbitrary lists of distinct vertices. A directed triangle in each of the four signed motifs rules out every embedding into the witness. [Certificate](../../Maths/Counterexample/Certificate.lean) |
| Forward face convergence. | Three faces use weighted entropy and coercive quadratic estimates. On the fourth, the logarithmic derivative equals $-23-865x_4$. Species 4 decays exponentially, and a dissipative estimate gives convergence of the four surviving coordinates. [Three faces](../../Maths/Counterexample/EasyFaces.lean) · [Fourth face](../../Maths/Counterexample/Connections.lean) |
| Four actual heteroclinic orbits. | `entire_cycle_edge` constructs a solution on the whole real line for each edge. Time-shifted trajectories approach an entire solution, and a uniform differential estimate verifies its equation. Each solution lies in the prescribed relative interior and has both required limits. The first also has an explicit logistic formula. [Construction](../../Maths/Counterexample/CompactEdges.lean) · [Entropy estimate](../../Maths/Counterexample/EntropyExit.lean) · [Explicit orbit](../../Maths/Counterexample/Orbit.lean) |
| The boundary cycle itself attracts. | Near each saddle, equal invader densities provide a common clock on outgoing orbits. Contraction in the resident coordinates gives a unique outgoing branch up to a time shift. Nearby trajectories that leave a small ball exit near that branch. On each invader-deleted facet the terminal equilibrium attracts. Propagating its neighborhood backwards through the finite chain proves `witness_boundary_attracts`. [Uniqueness](../../Maths/Counterexample/BranchUniqueness.lean) · [Exit classification](../../Maths/Counterexample/ExitCapture.lean) · [Boundary attraction](../../Maths/Counterexample/BoundaryCycle.lean) |
| A neighborhood in the full orthant is attracted. | With weights $(200,17,88,2620)$ the four node growth margins are strictly negative. The proof obtains a common integration window on the actual connections, extends contraction to a neighborhood, and combines it with boundary attraction. Compactness lifts the resulting sampled estimates to all forward real times and gives Lyapunov stability. [Weighted product](../../Maths/Counterexample/Attraction.lean) · [Boundary transfer](../../Maths/Counterexample/BoundaryTransfer.lean) · [Application to the global flow](../../Maths/Counterexample/CycleAttraction.lean) |

The manuscript gives a shorter mathematical proof by applying published stability results. The Lean development proves the required stability statements for this system. The exact Python checker provides an independently executable calculation of the finite data. Numerical trajectories play no role in either proof. [Standalone paper](paper.pdf) · [Exact checker](verify.py)

The supplementary invasion-graph argument in §7 of the written proof also has a Lean check. It characterizes every real nonnegative equilibrium on the face $x_3=0$ using a rational table indexed by all 32 supports. Exactly 18 supports are feasible, and the full support is infeasible. The graph has 72 directed edges. A strictly increasing integer rank on every edge excludes every directed cycle. [Invasion graph](../../Maths/Counterexample/InvasionGraph.lean)

## Independent verification with Rattle

The 20 modules of the original targeted replay and two other modules from the default audit, `Orbit` and `InvasionGraph`, form the 22-module project input. The [40 named statements](../../verification/rattle/paper-1/main/roots.txt) include the concrete counterexample, the open basin and the implication from the common ecological definition. A [second selection](../../verification/rattle/paper-1/graph/roots.txt) checks membership of both graph lists, absence of duplicates and nonzero invasion rates for absent species in the face. Neither graph calculation is needed for the dynamical proof.

The original Lean 4.34.1 and compatibility Lean 4.35.0 queries agree byte for byte. Both AnTT kernels accepted the named translations and, separately, every declaration in the corresponding translation outputs. The [mathematical review](../../verification/rattle/paper-1/review.md) explains the correspondence. The [replay guide](../../verification/rattle/) distinguishes the two foundations and records the trust placed in native natural arithmetic.

## Reproducing the audit

Run these commands from the repository root on Linux or in WSL, with Python 3, Bash and the pinned Lean toolchain available. The project uses Lean 4.34.1 and mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
lake exe cache get
bash scripts/check.sh
python3 scripts/check_kernel.py
python3 research/counterexample/verify.py --details
```

The default build covers 756 modules. The [Paper 1 record](../../verification/verified/paper-1/) covers the 20-module dependency closure of `Maths.Counterexample.Permanence` with zero warnings. The [full classification](../../verification/README.md) uses a separate build. The source guard rejects admissions, custom axioms, native decision shortcuts and implementation overrides. The declaration audit checks transitive axiom dependencies, including unused declarations. Its allowlist contains propositional extensionality, classical choice and quotient soundness. Two negative controls deliberately introduce an unused admission and a custom axiom in isolated projects and require the audit to reject both. Finally, Lean's `leanchecker` replays each project module with the pinned dependencies. The checker uses Lean's kernel. [Source guard](../../scripts/check_sources.py) · [Axiom audit](../../Maths/Audit.lean) · [Negative controls](../../scripts/check_negative_controls.py) · [Kernel replay](../../scripts/check_kernel.py)

Lean reports exactly `[propext, Classical.choice, Quot.sound]` for `witness_boundary_attracts`, `witness_cycle_attracts`, `six_species_counterexample` and `open_basin_with_species_approaching_zero`. To inspect a particular result, import `Maths.Counterexample.Counterexample` and run `#print axioms Maths.Counterexample.six_species_counterexample`.

For a targeted replay after building the module, run

```sh
lake --wfail build Maths.Counterexample.Permanence
lake env leanchecker -v Maths.Counterexample.Counterexample
```
