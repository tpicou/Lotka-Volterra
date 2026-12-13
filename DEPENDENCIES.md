# Dependency maintenance

The Windows certificate workflows share `requirements-ci.txt`. Its initial
cvc5 1.4.2, z3-solver 5.4.1.0 and SymPy 1.14.0 pins exactly match the previous
inline installs. Existing manual and reusable research workflow triggers remain
unchanged. No definition, certificate, Lean source or solver version changed.

Dependabot checks Python and GitHub Actions weekly. Routine proposals have a
seven-day cooldown and compatible solver updates are grouped. Security updates
have a separate group; no advisory or major security proposal is ignored.
The dependency PR check uses CPython 3.14.10 on Windows to install the manifest,
check the installed graph and exercise native cvc5/Z3 arithmetic and SymPy.
The existing definition and obstruction checks continue to run on all PRs.

The small dependency check is not a replay of the mathematical certificates.
Before merging an actual solver-version change, review upstream compatibility,
run the affected manual certificate workflows against that exact commit, and
record the results with the PR. Preserve author-review requirements in AGENTS.md;
never change definitions or regenerate their fingerprints to obtain green CI.

Coverage limitations reviewed December 13, 2026 (PRO-122 / PRO-119):

- Lean/Lake is not supported by Dependabot. Retain Lean 4.34.1 and mathlib
  d13f23b723b8a846827a245b89c10fc7d3f11612 until separately validated.
- The inherited ProofWidgets revision 106ff4fafc74ef4ac99d81dbf3ab399118f497a5
  contains known widget/build-tool advisories. The latest upstream lock blob
  remains 06d5baf2fae78fed1fdae485f4c2c054a0bccfb2 and newer upstream needs
  Lean 4.37. Do not treat an incompatible parent update or a generated .lake
  edit as a durable fix. PRO-119 tracks supported parent/fork remediation with
  cache retrieval, full lake build and fresh proof-checker validation.
- Inline/native tools, C# framework compilation, the vendored Typst wheel,
  solver native libraries and transitive Python packages need review beyond
  direct-package metadata. Readable empty alert results are not a clean audit.

Owner: tpicou. Reassess residual coverage by December 20 or earlier on an
actionable upstream change. This maintenance does not establish mathematical
source exploitability, change research conclusions or constitute a proof audit.

## Z3 5.5 proposal (December 13, PRO-125)

The proposed Z3 wheel changes from 5.4.1.0 to 5.5.0.0; cvc5 and SymPy remain
unchanged. The December 5 release exceeds the seven-day cooldown. Upstream
replaces the legacy string/sequence solver and changes related solver internals.
The existing certificate scripts use arithmetic, but that does not establish
compatibility on its own. The required acceptance gate is an exact-commit replay
of the existing Six-species classification workflow, including its reusable
boundary and return-certificate jobs, plus dependency and definition PR checks.
Record successful run evidence in the PR before merging. Preserve all certificate
inputs, expectations and author-review fingerprints if a check fails.
