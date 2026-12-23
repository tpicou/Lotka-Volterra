# No bounded forbidden-subgraph test for Lotka–Volterra permanence

For every size cutoff $k$, there is a strongly connected interaction graph with negative diagonal and exactly one negative arrow on each simple directed cycle of length at least two, with the following properties.

* The graph admits an integer Lotka–Volterra system with a positive equilibrium and an asymptotically stable four-orbit cycle on the boundary. A nonempty open set of strictly positive trajectories approaches that cycle.
* For every signed subgraph on at most $k$ vertices, every compatible realization with a positive equilibrium $a$ has every positive trajectory converging to $a$.

Consequently, no family of forbidden signed subgraphs of bounded order characterizes qualitative permanence, even on strongly connected inputs satisfying the cycle condition. An embedding may omit vertices and arrows and must preserve the signs of the arrows it keeps. [Read the paper](paper.pdf) · [Editable Typst source](paper.typ) · [Detailed proof and attribution](proof.md)

## From six species to arbitrary dimension

The six-species classification finds 49 minimal obstructions. The earlier one-relay example avoids the four five-species motifs. This sequel inserts any number $m$ of relays with the same unit-speed equation. The full feedback loop supports the attracting cycle at every length. For $m=\max(0,k-2)$ the loop has more than $k$ vertices, so every signed subgraph within the cutoff misses a vertex of the loop. The remaining forest admits a diagonal Lyapunov function for every compatible interaction matrix. [Six-species classification](../six-species-classification/) · [One-relay example](../counterexample/)

For $m=2$ the loop has five vertices. The argument above covers subgraphs on at most four vertices. A separate calculation gives a stronger result in this example. Each of the seven one-vertex deletions passes the [six-species classifier](../six-species-classification/classify.py), so the [classification theorem](../../Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean) gives qualitative permanence for all seven restrictions. The arbitrary-length proof uses the forest argument independently of this check.

## Lean proof

Import `Maths.LotkaVolterraObstructions` for the full development. Its 61 proof modules comprise 51 modules in this paper’s directory, eight shared with the six-species project and two shared Lotka–Volterra modules. The theorem `RelayChain.Obstructions.no_bounded_strong_obstructions_common` uses the [common definition of qualitative permanence](../../Maths/LotkaVolterra/Permanence.lean). [Public entry point](../../Maths/LotkaVolterraObstructions.lean) · [Proof directory](../../Maths/LotkaVolterraObstructions/)

| Claim | Lean source |
| --- | --- |
| No bounded forbidden family even on strongly connected admissible inputs | [StrongHosts.lean](../../Maths/LotkaVolterraObstructions/StrongHosts.lean) · [Common permanence formulation](../../Maths/LotkaVolterraObstructions/PermanenceContract.lean) |
| Convergence to equilibrium for every compatible small signed subgraph | [BrokenOrder.lean](../../Maths/LotkaVolterraObstructions/BrokenOrder.lean) |
| The attracting set is exactly the four connecting orbits and their four equilibrium endpoints | [CyclePoints.lean](../../Maths/LotkaVolterraObstructions/CyclePoints.lean) |
| For every relay length, a nonempty open set stays strictly positive and its distance to the cycle tends to zero | [CycleAttractor.lean](../../Maths/LotkaVolterraObstructions/CycleAttractor.lean) |
| Independent proof that the least population tends to zero on an open set | [Theorem.lean](../../Maths/LotkaVolterraObstructions/Theorem.lean) |

## Independent verification with Rattle

The [mathematical review](../../verification/rattle/paper-3/review.md) connects the 34 named statements and the additional `classify_outgoing` theorem to the paper. Both AnTT kernels checked their translations. [Reproduction and trust assumptions](../../verification/rattle/) · [Checked statements and evidence](../../verification/rattle/paper-3/)

The arbitrary-cutoff theorem is independent of the six-species classification. The seven one-vertex deletions in the example pass the finite sign tests. Inferring qualitative permanence there invokes Paper 2’s sufficiency theorem. That cited result has its own Lean verification and lies outside this AnTT check.

## Replay

Run the commands below from the **repository root** using Python 3.9 or later. The exact-arithmetic checks use the Python standard library.

```sh
python -B research/lotka-volterra-obstructions/verify.py
```

This checks equilibria, invasion rates, loop signs and logarithmic identities at ten relay lengths through 64, all 848 broken-loop edge subsets for zero to two relays, and all seven one-vertex deletions of the seven-species host against the six-species classifier. The Lean theorems quantify over arbitrary relay length. [Exact checker](verify.py)

With Elan installed, Lake selects Lean 4.34.1 from [lean-toolchain](../../lean-toolchain). Run these commands from a checkout of this repository. The Paper III check uses the dependencies pinned in [lake-manifest.json](../../lake-manifest.json) and needs no separate six-species data archives.

```sh
lake exe cache get
lake --wfail build Maths.LotkaVolterraObstructions
python -B research/lotka-volterra-obstructions/verify_lean.py --jobs 1
```

The replay script checks the pinned toolchain and dependency revisions, builds the 63 modules in the paper's import closure in a fresh directory, and invokes `leanchecker` on each. The 63 modules comprise 61 proof modules, the audit and the entry point. The script checks that the audit lists all 61 proof modules, including the bridge to the common permanence definition.

The [warning-free replay](../../verification/verified/paper-3/build-and-replay.txt) covered all 63 modules. The audit checked 1,002 declarations, including 772 theorems. It covers private declarations and admits only `propext`, `Classical.choice` and `Quot.sound`. [Replay script](verify_lean.py) · [Axiom audit](../../Maths/LotkaVolterraObstructions/Audit.lean)

The PDF was built with Typst 0.15.2 and Libertinus Serif. From the repository root, run `typst compile research/lotka-volterra-obstructions/paper.typ`.
