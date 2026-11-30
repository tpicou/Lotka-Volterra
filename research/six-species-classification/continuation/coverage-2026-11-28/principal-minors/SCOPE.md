# Positive principal minors for every original profile A matrix

`ProfileAPrincipalMinors.lean` proves

```
ProfileARealization.RealizesCanonical B
  → PrincipalGrowth.PrincipalPositive 6 (-B).
```

This quantifies over arbitrary real coefficients with the exact canonical
profile A signs and zeros, including arbitrary strictly negative diagonal
magnitudes. **No positive-equilibrium hypothesis is required.** The
principal-minor property is proved, not supplied as an input.

## Proof structure

The literal normalized matrix has 63 nonempty sorted principal submatrices.
For each, Lean proves its determinant equals an explicit polynomial with
positive coefficients, proves strict positivity from the twelve parameter
signs, and checks every simultaneous row/column deletion against the smaller
principal matrix. The 63 polynomials contain 162 positive terms altogether.
The recursive `PrincipalPositive` definition treats dimension zero as true;
the six-dimensional proof therefore handles every deletion order through
the empty matrix as well.

`generate.py` is an untrusted source producer. The generated expressions are
checked by Lean's determinant expansion and `ring`; positivity and every
deletion link are also Lean proofs. The generator's assertion that its
coefficients are positive is only a development check. No external symbolic
calculation, solver result, `native_decide`, or unverified certificate is an
axiom of the theorem.

The six public theorems are:

- `principal_positive`: the actual displayed twelve-parameter matrix.
- `principal_positive_relabel`: simultaneous permutation preserves the
  complete recursive property. The proof constructs the induced permutation
  after each deletion and uses determinant invariance.
- `principal_positive_row_scale`: arbitrary positive row scalings preserve
  the property, by determinant multiplication and induction through deletions.
- `canonical_principal_positive`: exact canonical-coordinate transport.
- `original_principal_positive`: every original compatible matrix.
- `original_determinant_positive`: full determinant positivity as a corollary.

The original-matrix theorem uses the auxiliary vector q=1 solely to invoke
the already proved algebraic parametrization. This divides each original
row by its positive negative-diagonal magnitude. Positive row scaling then
recovers -B. The argument does not assert that q=1 is an equilibrium or that
row scaling preserves trajectories.

## Verification

The normalized 63-minor construction was freshly compiled and kernel-replayed
in development. The generic permutation/scaling and original-coefficient
transport proofs were independently compiled in a development probe, then
merged unchanged into the final module. The checkpoint's integrated receipt
freshly checks the final combined source and supplies its final source/object
hash binding and transitive axiom audit. The coverage agent independently
reviews the generated identities, deletion links and original transfer.

`transport.lean.inc` is the hand-written generator fragment. `Transport.lean`
and `transport-development.log` record the earlier isolated development
probe; the probe imported the preceding normalized-only build. After the
merge, the delivered module is the combined source under `Maths/`, not that
historical probe. Re-running `generate.py` reproduces the combined source.

## Remaining application

This removes one foundational assumption from the profile A classification
chain. It does not yet identify every scanner sign with an actual face
growth sign or prove exhaustive dynamical root coverage.

The immediate useful corollary is a strict missing-species invader at every
proper physical equilibrium. For a positive equilibrium q and any distinct
resident equilibrium x, apply `PrincipalGrowth.sign_of_nonzero` to -B and
x-q. Since growth(q)=0 and x_i growth_i(x)=0, its positive sign product
simplifies to `q_i growth_i(x)>0`. Thus some growth_i(x)>0, and the resident
equation forces x_i=0. This short composition is recorded as the next step;
it is not claimed as an additional theorem in this frozen checkpoint.
