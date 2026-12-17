# Certificate sources

These dated records describe the methods available at each stage. The [class index](../lean-coverage.tsv) lists certificate tables and a [collective Lean proof](../../../Maths/SixSpeciesClassification/Hybrid/Combined680.lean) for all 680 classes in this cohort. See the [proof map](../verification-review.md) for the unrestricted theorem. The [census instructions](../census.md) describe how to regenerate and compare the totals.

| Family or argument | Evidence |
| --- | --- |
| Profile A | [Boundary-measure coverage and replay](profile-a-uvw-localization-2026-11-29/) |
| Averaged patterns | [Eight-class theorem and certificate inputs](../averaged-family/) |
| Distinct patterns | [Sixteen-class theorem and certificate inputs](../distinct-family/) |
| Two optional losses | [Four-class theorem and certificate inputs](../ordered-family/) |
| Eight frontier classes in H02, H03 and H11 | [Boundary checks and two-solver replay](frontier-2026-11-29/) |
| Three shared-driver classes in H04 and H12 | [Growth-rate comparison and two-solver replay](driver-order-2026-11-29/) |
| Pooled sources in B01 | [Local theorems and two-solver replay](b01-verification-2026-11-29/) |

Some checkers locate their inputs by an exact relative path and verify their SHA-256 digests. Those inputs retain their original filenames.

## Replaying symbolic certificates

Use Python 3.12 with SymPy 1.14.0 and mpmath 1.3.0 for the symbolic checks. For the two-solver replays, use cvc5 1.4.2 and z3-solver 5.4.1.0. The [classification workflow](../../../.github/workflows/lotka-volterra-six.yml) contains the scanner build commands and the individual replay commands.

In the distributed manifests, paths identify files relative to the repository or to the installed symbolic packages. File digests authenticate those inputs. The three optional Profile A root audits also record the compiler and scanner fingerprints from the original run. The public replay builds the scanner from source. The symbolic cache identifies the running interpreter by its digest. Five additional certificate descriptions in the final classifier affect its reporting text only. The ordered-mixture checker also supports selecting the single worked example in the reader’s guide.
