# Two positive-input permanence certificates

Two previously open twelve-interaction classes now have complete exact
boundary-mixture certificates. The new arguments check the changed
coefficients and physical growth signs explicitly.

| Class | Main new argument | Roots | Obligations |
|---|---|---:|---:|
| `6a5988810:a0980010` | Compensated slope, a concave quadratic, and nested-support effective gains | 10 | 31 |
| `7298a2210:601020200` | Separate loss-sign branches, physical resident coordinates, and positive threshold/slope decompositions | 9 | 21 |

Together these certificates cover **19 fresh roots and 52 obligations**:
28 arithmetic refutations, 20 analytic selector exclusions, and four finite
sign exclusions. Every arithmetic assertion subset is regenerated and
checked by both Z3 and proof-checking cvc5. Complete root and selector
coverage is checked separately from each local analytic lemma.

The four-support proof replaces an unnecessarily strong auxiliary-factor
condition with positivity of a compensated slope. The remaining expression
is concave in a parameter restricted by physical resident inequalities.
Its lower endpoints have 8,752 and 13,771 strictly positive integer
coefficients. The second expansion handles an additional resident support;
the constant-term proofs explicitly reuse the earlier ordinary and
effective-gain certificates. The complementary growth-sign branch is
accepted only when existing exact finite rules exclude it.
[Core proof](continuation/execute-2026-11-27/gain-four/PROOF.md) ·
Six support variants ·
[Public helper](gain_four_supports.py).

The five-support proof allows the two loss coefficients to have different
signs. It uses the actual positive resident coordinates instead of assuming
`c>1`. Both sign branches are excluded. Three positive-polynomial margins,
with 1,306, 411, and 1,314 terms, complete the affine threshold and slope
argument. The replacement and combined resident-support variants are
included. [Complete proof](continuation/execute-2026-11-27/positive7298/POSITIVE-PROOF.md) ·
[Public helper](positive_input_supports.py).

All **25,554 new positive coefficients** agree with independent SymPy
constructions. The matrix equations, normalization maps and guard conditions
have separate exact audits. Independent mathematical reviews check the
inequality directions, strictness, parameter domains and support replacements.

Lean checks the reusable [concave interval lemmas](../../Maths/SixSpeciesClassification/IntervalQuadratics.lean)
and [sign-aware five-weight elimination](../../Maths/SixSpeciesClassification/SignedFiveSupport.lean).
Both modules pass kernel replay; the integrated dependency audit uses only
the standard allowed axioms. The case-specific positivity arguments use
written proofs and independently checked exact arithmetic. This is not an
end-to-end Lean formalization of the dynamical permanence theorem.

The expanded public twelve-interaction package contains five classes,
54 roots and 136 obligations: 76 arithmetic, 52 analytic and eight finite
sign exclusions. Replay with:

```text
python -O check_eleven_mixtures.py --package twelve --z3 Z3_EXECUTABLE --scope-command ANCHOR_SCOPES_EXECUTABLE --seconds 120
```

[Supplementary proof and certificate methods](supplement/supplement.pdf).
