# When species elimination preserves persistence in Lotka–Volterra systems

**The face theorem.** Eliminate a common target resident using the scalar Schur complement at the original speed. If every reduced boundary equilibrium missing a retained target has nonnegative reconstructed abundance for the eliminated species, the original persistence weights certify the retained targets. A zero lift is allowed. With the remaining loss, endpoint and ambient stability certificates, the corresponding ordered cycle has an open basin of strictly positive initial conditions in each dimension. [Paper](paper.pdf) · [Editable source](paper.typ) · [Face theorem](../../Maths/LotkaVolterraRelayReduction/NonnegativeLift.lean) · [Cycle theorem](../../Maths/LotkaVolterraRelayReduction/LiftCycle.lean)

**The seven-model theorem.** Each of the seven six-to-five-species deletions has five connecting faces. On every relevant reduced equilibrium the stored weights from the corresponding source face, restricted to retained species, give a weighted invasion rate of at least one. Each model attains equality. Three models satisfy the nonnegative-lift condition. The other four have 85 negative lifts between them, and still pass the original-weight test. The reduced cycles and their positive open basins are proved using those weights. [Lean theorem and equality witnesses](../../Maths/LotkaVolterraRelayReduction/CatalogueWeights.lean) · [Lift verdicts](../../Maths/LotkaVolterraRelayReduction/CatalogueLifts.lean) · [Exact checker](catalogue_weights.py)

## Replay

From a fresh checkout, use Python 3.10 or newer and the Lean version in the repository's `lean-toolchain`. Run in the repository root.

~~~sh
python -B research/lotka-volterra-species-elimination/catalogue_weights.py
lake exe cache get
lake build Maths.LotkaVolterraRelayReduction
lake env leanchecker -v Maths.LotkaVolterraRelayReduction
~~~

The Python command uses only the standard library. It checks the model coefficients and species labels against the original and pruned [six-species manifests](../six-species-classification/), computes the face/support counts and exact minima, and checks the generated Lean certificate tables byte-for-byte after newline normalization. To regenerate the tables, add `--write`. The rational solver stops on a singular support. The mathematical certificate lemma covers every real equilibrium to which a valid row applies.

The Lake target imports the paper's complete local proof dependencies and runs the [axiom audit](../../Maths/LotkaVolterraRelayReduction/Audit.lean). The audit checks declarations by module of origin, including private proofs, against `propext`, `Classical.choice` and `Quot.sound`. The last command replays the fourth paper's compiled modules in Lean's kernel. To include every compiled project dependency from a checkout in which only this paper has been built, use `lake env leanchecker -v Maths`.

To rebuild the PDF, run `typst compile paper.typ` in this directory. The editable source uses the same Libertinus typography as the preceding paper.
