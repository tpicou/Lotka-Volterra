# No bounded forbidden-subgraph test for Lotka–Volterra permanence

For every size cutoff $k$, there is a strongly connected interaction graph with negative diagonal and exactly one negative arrow on each simple directed cycle of length at least two, with the following properties.

* The graph admits an integer Lotka–Volterra system with a positive equilibrium and an asymptotically stable four-orbit cycle on the boundary. A nonempty open set of strictly positive trajectories approaches that cycle.
* For every signed subgraph on at most $k$ vertices, every compatible realization with a positive equilibrium $a$ has every positive trajectory converging to $a$.

Consequently, no family of forbidden signed subgraphs of bounded order characterizes qualitative permanence, even on strongly connected inputs satisfying the cycle condition. An embedding may omit vertices and arrows and must preserve the signs of the arrows it keeps. [Read the four-page paper](paper.pdf) · [Editable Typst source](paper.typ) · [Detailed proof and attribution](proof.md)

## From six species to arbitrary dimension

The six-species classification finds 49 minimal obstructions. The earlier one-relay example avoids the four five-species motifs. This sequel inserts any number $m$ of relays with the same unit-speed equation. The full feedback loop supports the attracting cycle at every length. For $m=\max(0,k-2)$ the loop has more than $k$ vertices, so every signed subgraph within the cutoff misses a vertex of the loop. The remaining forest admits a diagonal Lyapunov function for every compatible interaction matrix. [Six-species classification](../six-species-classification/) · [One-relay example](../counterexample/)

## Lean proof

Import `Maths.LotkaVolterraObstructions` for the full development. It uses eight invariant-measure modules from the six-species project. [Public entry point](../../Maths/LotkaVolterraObstructions.lean) · [Proof directory](../../Maths/LotkaVolterraObstructions/)

| Claim | Lean source |
| --- | --- |
| No bounded forbidden family even on strongly connected admissible inputs | [StrongHosts.lean](../../Maths/LotkaVolterraObstructions/StrongHosts.lean) |
| Convergence to equilibrium for every compatible small signed subgraph | [BrokenOrder.lean](../../Maths/LotkaVolterraObstructions/BrokenOrder.lean) |
| The attracting set is exactly the four connecting orbits and their four equilibrium endpoints | [CyclePoints.lean](../../Maths/LotkaVolterraObstructions/CyclePoints.lean) |
| For every relay length, a nonempty open set stays strictly positive and its distance to the cycle tends to zero | [CycleAttractor.lean](../../Maths/LotkaVolterraObstructions/CycleAttractor.lean) |
| Independent proof that the least population tends to zero on an open set | [Theorem.lean](../../Maths/LotkaVolterraObstructions/Theorem.lean) |

## Replay

Run the commands below from the **repository root** using Python 3.9 or later. The exact-arithmetic checks use the Python standard library.

```sh
python -B research/lotka-volterra-obstructions/verify.py
```

This checks equilibria, invasion rates, loop signs and logarithmic identities at ten relay lengths through 64, all 848 broken-loop edge subsets for zero to two relays, and all seven one-vertex deletions of the seven-species host against the six-species classifier. The Lean theorems quantify over arbitrary relay length. [Exact checker](verify.py)

With Elan installed, Lake selects the repository's pinned Lean toolchain. Fetch the dependency cache, build the paper's public entry point, and run the independent kernel replay.

```sh
lake exe cache get
lake build Maths.LotkaVolterraObstructions
python -B research/lotka-volterra-obstructions/verify_lean.py --jobs 3
```

The replay script checks the pinned toolchain and dependency revisions, builds the 60 modules in the paper's import closure in a fresh directory, and invokes `leanchecker` on each. The axiom audit checks 991 declarations across 58 proof modules, including 766 theorem declarations. It covers private declarations and admits only `propext`, `Classical.choice` and `Quot.sound`. [Replay script](verify_lean.py) · [Axiom audit](../../Maths/LotkaVolterraObstructions/Audit.lean)

To rebuild the PDF from the repository root, run `typst compile research/lotka-volterra-obstructions/paper.typ`.
