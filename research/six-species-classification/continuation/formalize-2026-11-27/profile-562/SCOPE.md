# Profile 562 local exclusion in Lean

`Maths/SixSpeciesClassification/Profile562Exclusion.lean` freshly compiled and passed `leanchecker` kernel replay. The exact module and object hashes are bound in `verification.json`. The printed axiom lists for the substantive theorems contain only `propext`, `Classical.choice`, and `Quot.sound`. The parent performs the final integrated source scan and transitive axiom audit; this private run did not edit shared dependency caches.

The module proves the complete scalar exclusion for both middle sectors, rather than assuming the target rate comparisons:

- `fixed_signs` obtains positive fixed-face deviations and gains from their literal polynomial equations.
- `terminal_signs` derives the terminal signs, the strict actual face53 gain comparison, and the row1 ratio comparison from resident equations, physical populations, and the weak terminal row4 inequality. The terminal offset `u` may be negative.
- `face58_signs` derives positive `w58`, negative `u58`, and strictly positive missing-species growth from physical species1 and the already-derived terminal bound.
- `middle_tau_positive` uses actual nonnegative normalized weights for faces26/30/58; physical58 is required only when selected.
- `no_saturated_first` derives all remaining middle signs and both product comparisons, then contradicts the four positive weighted rows. It assumes actual resident equations and retained weak row2, not any final cone/product gap.
- `no_saturated_second` admits nonnegative masses at27 and58 initially. Saturation forces both positive (therefore includes the two singleton exclusions), derives all loss/gain signs, proves the second strict product, and contradicts the five weighted rows.

The theorem boundary remains explicit. `Geometry`, `FirstMiddle`, and `SecondMiddle` contain scalar equations obtained from the literal face systems and actual affine averages. The canonical matrix-to-equation identification, bit-mask support enumeration and fresh finite root coverage are verified by the separate exact Python certificate and its independent reconstruction; they are not encoded in this Lean module. No trajectory, permanence, global n=6 classification, or end-to-end dynamical bridge is formalized here.

Reproduce the private compile and kernel replay with the configured Windows Python runtime:

```text
python check.py --kernel
```
