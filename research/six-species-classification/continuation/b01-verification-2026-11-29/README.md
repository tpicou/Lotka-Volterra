# The 24 B01 classes

All 24 B01 classes have positive certificates. They account for 17,280 labelled patterns. [Class keys](../../b01-mixtures.tsv)

| Classes | Structural exclusions | Arithmetic replay |
| --- | --- | --- |
| 17 without y or z | 595 uses of the pooled theorem and 56 finite cuts | 177 grouped queries |
| Three with z | 12 finite cuts | 210 grouped, six proper-carrier feasibility and 24 ratio, midpoint or chart queries |
| Four with y | 40 uses of the y-pooled theorem | 119 grouped, four proper-carrier feasibility, 32 column and 16 chart queries |

The public checker regenerates 1,291 obligations from the scanner. Z3 and cvc5 with proof checking both return UNSAT on the authenticated assertion subsets for all 588 arithmetic obligations. There are 576 distinct arithmetic formulas. A subset removes constraints from an original query, so its infeasibility implies infeasibility of the full query. Each structurally justified selection becomes a cut in its root's grouped query. [Root manifests](../../b01-mixture-proofs.jsonl) · [Formula digests and assertion indices](../../b01-mixture-assertions.jsonl) · [Public checker](../../check_eleven_mixtures.py)

## Link to the mathematical hypotheses

Claude Opus 5.5 contributed the two local Lean exclusions used here. The signed matrix for each class has a unique simultaneous row and column permutation into the proof's coordinates. For each positive-weight face the checker derives physical feasibility and proves the required growth signs using that root's record. In the pooled case, if only face 27 is selected, deleting species 0 supplies the physical equilibrium at 26 and its weight stays zero. In the y case all 40 cuts select face 26 itself and exactly one of 49 and 51. The other terminal has weight zero, so the antecedent of the joint-terminal hypothesis is false. The y profiles have a, m and p equal to zero. [Gate and missing-hypothesis controls](../../b01_pooled.py) · [Face-27 transport](../../../../Maths/SixSpeciesClassification/B01PooledDefinitions.lean#L96) · [Pooled exclusion](../../../../Maths/SixSpeciesClassification/B01PooledExclusion.lean) · [Y-pooled exclusion](../../../../Maths/SixSpeciesClassification/B01YExclusion.lean)

Two rational realizations check that the simultaneous physical hypotheses can occur. In `1ecd12c20` the sum a + n + t is zero, both sources and both terminals are physical, and all four invasion guards hold. In `2cd9b0810` the positive y input is 1/8 and the physical points allow either single terminal. Lean checks all resident equations, resident abundances, and strict guards directly. [Rational examples](../../../../Maths/SixSpeciesClassification/B01PhysicalExamples.lean)

The class verdict combines these finite checks and the local Lean theorems with the [boundary-component argument](../../PORTFOLIO-MINORS.md).

## Reproduction

From `research/six-species-classification`, compile `AnchorScopes.cs`, `AnchoredItineraries.cs` and `AnchorArithmetic.cs` together. With .NET Framework on Windows and a Python environment containing cvc5, run

~~~powershell
$scanner = Join-Path $env:TEMP 'B01-AnchorScopes.exe'
& "$env:WINDIR\Microsoft.NET\Framework64\v4.0.30319\csc.exe" /nologo /optimize+ "/out:$scanner" AnchorScopes.cs AnchoredItineraries.cs AnchorArithmetic.cs
python check_eleven_mixtures.py --package b01 --z3 z3 --scope-command $scanner
~~~

With Mono, compile using `mcs -optimize+ -r:System.Numerics -main:AnchorScopes -out:/tmp/B01-AnchorScopes.exe AnchorScopes.cs AnchoredItineraries.cs AnchorArithmetic.cs`, then pass `--scope-command mono /tmp/B01-AnchorScopes.exe` as the final argument. The checker tests the missing physical and strict-growth hypotheses, family membership, and joint-terminal rejection, and runs the three solver controls.

From the repository root, run `lake build Maths`, `lake env lean Maths/Audit.lean`, `python scripts/check_sources.py` and `python scripts/check_negative_controls.py` for the Lean checks. The [census instructions](../../census.md) reproduce the enumeration and classifier tables.
