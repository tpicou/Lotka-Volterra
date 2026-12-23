# Rattle verification of the counterexample and the unbounded obstruction theorem

**23 December 2026.** Two AnTT kernels accepted translations of [44 results in Paper 1](paper-1/) and [35 in Paper 3](paper-3/). A separate mathematical review compared their hypotheses, definitions and conclusions to the Lean statements and the manuscripts. The results include the invasion graph and the outgoing-orbit classification. See the [per-theorem index](shared/named.tsv) and the [translation review](shared/).

| Check | What the record establishes |
| --- | --- |
| Original Lean | The [warning-free project](../verified/) uses Lean 4.34.1 and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The only permitted Lean dependencies on axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| Compatibility | Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` compiled and replayed the relevant modules. All four queries gave byte-identical statement and axiom output across the two Lean versions. One compatibility substitution in Paper 3 makes the constant codomain family explicit. |
| Translation | [Rattle at 3237c14](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib) exported the selected proof dependencies. Each group passed a named check and an independent fresh-cache `--all` check of every emitted draft. Both `antt` and `antt-core` accepted each check. Every failure and omission ledger was empty. The emitted drafts cover the selected translations, a different scope from the original whole-project Lean audit. |
| Correspondence | The paper reviews match each statement to its intended use. The shared review compares type and definition dependencies, arithmetic replacements, casts and overrides. It establishes correspondence by inspection and computation. There is no general proof that the translator preserves meaning. |

## Trust and limits

AnTT has its own [rules and assumptions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/TRUST.md). Native natural arithmetic is trusted. All 79 named statements report excluded middle. All except `Maths.Counterexample.negative_diagonal` also report the library's epsilon witness. Each separate `eps_exists` check uses excluded middle and choice, with 256 supporting items and zero native answers. The full axiom listings include exactly those two principles and the epsilon witness. These are properties of the AnTT runs. No Lean axioms were added.

The [scope of Paper 3](paper-3/) excludes the cited classification result from Paper 2. Neither this check nor the earlier Lean audit proves the behavior of a machine-code executable. No total is obtained by adding overlapping draft or kernel counts.

## Check the release without compiling

From the repository root, use Python 3.12.

```sh
python3 -B verification/rattle/check.py
```

The checker verifies [SHA-256 digests](SHA256SUMS), project inputs, query and axiom lists, named statement text, dependency summaries, both kernel verdicts and declaration counts. The full input ledger for each group is in `modules.json`. The corresponding `results.json` includes the draft and base digests, checked signatures and report digests. The public text reports replace each temporary directory with `<RUN>`. The original digests identify the unedited reports. The large generated dumps, caches and per-root dependency listings are rebuilt locally.

## Rebuild the evidence

Use a separate Linux x86-64 workspace, a clean Git checkout with the recorded Lean sources, Lean 4.35.0 with Lake and its C toolchain, Git, Python 3.12 and Rust nightly 2026-08-15. Follow the [Paper 1](../../research/counterexample/LEAN.md) and [Paper 3](../../research/lotka-volterra-obstructions/#replay) instructions separately for the original Lean 4.34.1 replay. In the original project’s built environment, copy each group’s `Audit.lean.txt` to a fresh `Audit.lean` and run `lake env lean -DautoImplicit=false -DwarningAsError=true -E hasSorry Audit.lean`. Compare its output to the corresponding `lean-4.34.1.txt`.

Start the following commands from the repository root with a new scratch directory. Install Lean 4.35.0 and the specified Rust toolchain first. The mathlib cache and release builds require substantial local disk space. The shell runs one group at a time. Set host and container memory limits appropriate to the machine before starting.

```bash
set -euo pipefail
ulimit -s hard
work=$(mktemp -d)
git clone https://github.com/anthropics/rattle.git "$work/rattle"
git -C "$work/rattle" checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
git clone https://github.com/leanprover-community/mathlib4.git "$work/mathlib"
git -C "$work/mathlib" checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
export RUSTUP_TOOLCHAIN=nightly-2026-08-15 CARGO_BUILD_JOBS=1
export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
export CARGO_PROFILE_RELEASE_OPT_LEVEL=1 LEAN_NUM_THREADS=1
(cd "$work/rattle/antt" &&
  cargo build --release --locked -p antt -p antt-core &&
  cargo build --release --locked --manifest-path mathlib/tools/translate/Cargo.toml)
(cd "$work/mathlib" && lake exe cache get)
for group in paper1 graph paper3 outgoing; do
  python3 -B verification/rattle/replay.py "$group" "$work/$group" "$work/rattle" "$work/mathlib"
done
```

The [runner](replay.py) creates a new source and object tree, compiles with warnings as errors, replays every project module with `leanchecker`, repeats the query, builds the exporter and invokes the translator and both kernel checks. It rejects changed source or draft bytes, unexpected axioms, omitted declarations and changed statement or dependency reports. Use fresh output directories on subsequent attempts. A different compiler environment can affect generated bytes. Investigate any discrepancy before drawing conclusions. The mathematical reviews remain a separate part of interpreting a fresh run.
