# Replaying the classification

The theorem is in [FinalAssembly.lean](../Maths/SixSpeciesClassification/Hybrid/FinalAssembly.lean).
Read [InspectClassification](InspectClassification.lean) for its expanded quantifiers, graph predicates and the literal 49 patterns.
[CheckCover](CheckCover.lean) reconstructs it from the two certificate families without importing FinalAssembly or ProgressSlim.
[CheckRelease](CheckRelease.lean) type-checks additional published statements.
[AuditClassification](AuditClassification.lean) checks the project declarations in the classification environment, including auxiliary definitions.
These checks do not enumerate isomorphism classes or give a Lean proof of numerical census totals.

## Verified build of 20 December 2026

The [proof revision](https://github.com/tpicou/Lotka-Volterra/tree/e96d54a685e62f3bbcd4cf03a542768bf6458aaa) passed kernel replay for 2,890 modules with zero warnings. Its graph digest is `6fe5111429f5a5c755aeb6cca43359ac629fd646febd304e103bd24b74956dca`. See the [current module records](verified/classification/build.tsv), [four reader results](verified/classification/readers.txt) and [all five paper checks](verified/). The classification and default targets share 431 modules.

Run `python -B verification/check_records.py` from the repository root with Python 3.12 to verify the archived evidence. This checks both compressed classification audits, the exact theorem inventory, the default audit and the individual paper records. It requires no external datasets. The commands below describe a fresh build.

### Historical release of 17 December 2026

The clean classification build completed on 17 December 2026 with Lean 4.34.1 on Windows. It started with an empty project object directory and reused pinned dependency caches. All 2,890 project modules compiled and passed Lean's kernel replay. The [per-module record](clean.tsv) lists source, object and log digests and warning counts. There were 576 warnings. The transitive axiom audit accepted 537,349 project declarations including 480,187 theorems, allowing only propext, Classical.choice and Quot.sound.

The build used a separate driver before packaging. We matched the release sources, imports and proof inputs to that run, rechecked every saved replay log and compared the four reader sources. The proof graph SHA-256 is `80a9e6841738a4c575039a641e1c60c1c556b2539db3c432c47ec91d1b00a7e3`. These figures describe the earlier release. The current runner checks the revised graph and treats warnings as errors. The graph and logs do not establish the numerical orbit counts.

### Zero-warning maintenance revision

This revision requires exactly 537,348 declarations including 480,186 theorems. Removing two unused simplifier arguments in `PerturbedBox.rate_eq` eliminated the unused reverse `mul_assoc` theorem `_simp_1_4`. Lean renumbered the reverse `Finset.mul_sum` theorem from `_simp_1_5` to `_simp_1_4`. The retained helper has the same compiled type and proof. The public proof agrees after that one reference is renamed.

[The reader](readers.py) checks a SHA-256 digest of the complete mapping from theorem names to sorted transitive axiom lists, serialized with `replay.encode`. Only the original release inventory is adjusted to derive the digest. Every candidate theorem is checked under its emitted name. The Lean audit still checks the axiom allowlist for every declaration.

To reproduce the pin from the original Windows report, run the following from `verification` with the path to the archived release audit.

~~~sh
python -c "from pathlib import Path; import readers, sys; readers.verify_reference(Path(sys.argv[1]))" RELEASE_AUDIT
~~~

## Prepare a dedicated checkout

Use Python 3.12 with assertions enabled, Git with long paths enabled on Windows, and a fresh checkout of the exact release commit with line-ending conversion off.
Use `e96d54a685e62f3bbcd4cf03a542768bf6458aaa` for REV to reproduce the verified proof snapshot. The current branch also supports a fresh run using its own full `git rev-parse HEAD` as REV. Keep the checkout and REV fixed throughout. A checkpoint is bound to its exact revision.
Download the 15 six-inputs-NN.zip files listed in [archives.tsv](archives.tsv) from the [six-species release](https://github.com/tpicou/Lotka-Volterra/releases/tag/six-species-v1). With the GitHub CLI, run `gh release download six-species-v1 --repo tpicou/Lotka-Volterra --pattern "six-inputs-*.zip" --dir ARCHIVES`. Place them together in a separate directory ARCHIVES. Do not unpack them manually.
The installer checks all hashes and file names before installation. It requires a filesystem supporting hard links, preserves identical files, and refuses differing files. It creates 4,201 untracked input files (about 2.15 GiB). Keep them out of Git.
The other 87 inputs are versioned with the sources. [payload.tsv](payload.tsv) gives exact byte counts and hashes, with provenance relative to commit 297a6c2b36e382d6e0e44e46aa949a0741360846.

Run from the repository root. Replace uppercase arguments with actual values.

~~~sh
python scripts/check_definition_lock.py
python scripts/check_obstruction_status.py
python scripts/check_sources.py --self-test
python scripts/check_sources.py
python verification/test_replay.py
python verification/test_release.py
python verification/install_inputs.py --check-source
python verification/install_inputs.py --archives ARCHIVES
python verification/check_candidate.py .
python verification/replay.py plan --project . --revision REV
~~~

The default release check is separate. Run `bash scripts/check.sh` followed by `python scripts/check_kernel.py` with the pinned toolchain and dependencies available to Lake.
That path builds the ordinary Maths root (756 modules) and runs the default audit and its negative controls. It does not need the ZIPs. It can also require considerable memory.
Use a fresh default build directory. Lean 4.34.1 selects module prefixes, so the default replay requests Maths once with one Lean worker and verifies all 756 replay reports. Extra objects under that prefix fail the check. The classification runner keeps its objects in a separate directory.
The source scan checks the union of the roots and Maths/Audit.lean. The hosted workflow performs source and script checks only.

## Classification build

Use Lean 4.34.1 at 5045d0056413266e57c625dcd7c365b10e377c52. BIN is the directory containing lean and leanchecker.
PACKAGES is the Lake packages directory with the nine checkouts at the revisions in lake-manifest.json. Prepare it with Lake using the pinned manifest and Mathlib cache (`lake exe cache get`), or reuse a matching prepared cache. Each package except Cli needs its compiled library under .lake/build/lib/lean. The runner works offline.

Choose fresh OUT and REPORTS directories outside the checkout, toolchain and package cache.
Allow more than 130 GiB of disk for classification objects alone. The largest imports require substantial memory and swap space. Start with one job. The scheduler estimates memory from imported object sizes, with a 15 GiB allowance per process. It monitors available commit on Windows and memory plus swap on Linux. These are estimates, not a guarantee against memory exhaustion.

~~~sh
python verification/replay.py build --project . --revision REV --toolchain-bin BIN --packages PACKAGES --out OUT --jobs 1 --budget-gib 154
python verification/replay.py verify --project . --revision REV --toolchain-bin BIN --packages PACKAGES --out OUT
python verification/readers.py --revision REV --toolchain-bin BIN --packages PACKAGES --out OUT --reports REPORTS
~~~

Build compiles each of 2,890 modules from source into an initially empty tree and runs leanchecker on it. Each receipt binds the source, inputs, direct import objects, compiled object, log, and run identity. The build validates receipts, tools and package inventory again on completion. Any compiler warning fails the build. Inspect diagnostics in OUT/logs.
Use `resume` in place of `build` after interruption. Keep paths and revision fixed. Jobs and budget may change. Incomplete modules without receipts are rebuilt. Only remove a stale OUT/active lock directory after confirming no writer or child processes remain. For inconsistent receipts retain the evidence and start a new build elsewhere.
The verify command rehashes existing evidence. The readers command additionally compiles and kernel-replays the four checks and validates their output. Logs of those checks go to REPORTS.

The trust base includes the Lean distribution, compiled external dependencies, operating system and storage. Kernel replay uses Lean's own checker. Hashes detect changes against a trusted release and local receipts. They cannot authenticate an untrusted producer or establish that a mathematical definition expresses its author's intent.

## Distribution

Maintainers can reconstruct the data archives from a fully installed checkout with `python verification/package_inputs.py pack . NEW_DIRECTORY`. Check the result against archives.tsv before distribution. Compression versions may affect ZIP bytes.

The LRAT replay in Hybrid/OptionalBlocked.lean and Hybrid/OptionalLightBlocked.lean adapts the approach of Mathlib/Tactic/Sat/FromLRAT.lean, copyright 2022 Mario Carneiro, under the [Apache License 2.0](LICENSE-Apache-2.0.txt). The modifications use balanced conjunctions of blocks and project their proofs into the clause table. Source credits are retained.
