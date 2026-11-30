# Actual invariant measures for arbitrary profile A coefficients

`ProfileAActualMeans.lean` adds five public theorems. Its main result,
`invariant_actual_rates_exclusion`, composes the almost-everywhere resident
mean theorem with the arbitrary-coefficient `ProfileARealization.exclusion`.

The input matrix B is an arbitrary real realization of canonical key
`1c9530a20:140500800`. The intrinsic vector r is arbitrary subject to an
actual positive equilibrium q. No normalized coefficient matrix, extracted
parameter values or scalar resident equations are supplied by the caller.

The eight probability measures may live on different compact metric ambient
spaces. Each carries bounded continuous population coordinates and a
continuous measure-preserving evolution, with identity at time zero and
the actual resident population ODE on the unit time interval. Occupied
domains have globally nonnegative coordinates. Residents are strictly
positive almost everywhere under the corresponding probability; absent
coordinates are zero almost everywhere. The ambient space may contain
smaller faces, and resident populations may approach zero. No uniform
positive lower bound, integrable unregularized logarithm or ergodicity
assumption is imposed.

The canonical support order is49,57,51,43,46,28,60,29. The first three and
last three entries are alternative blocks with nonnegative normalized
weight triples;43 and46 are fixed. `mixtureOfFlows` requests the physical
and ODE assumptions only when the corresponding occupancy is positive.
Unused alternatives still have bounded-coordinate probability data but
need no nonnegativity, physicality, invariance or ODE hypotheses.

`mean_is_physical` applies `ResidentMeanAE` at speed one to the actual
original growth law. This does not discard normalized species speeds: the
original coefficient matrix already contains all rate factors, and later
normalization inside `ProfileARealization` retains them. `meanRate_eq`
identifies every original growth integral with growth at its population
mean, including missing-species invasion rates. `growth_blend` uses the
normalized weights to preserve the affine intrinsic term.

The final theorem starts with four positive block masses and six
nonpositive weighted integrals of the actual original per-capita rates.
It derives physical face equilibria at the actual means, constructs the
original-coefficient mixture, converts the six integral rows by exact
affine averaging, and invokes the already proved local exclusion. All49
specified source/terminal choices and zero-weight alternatives are included.

This is a statement about mean populations and growth integrals. An
invariant probability is not asserted to equal a point mass at its mean,
nor to be a finite mixture of equilibrium point masses. Constructing the
relevant probabilities from every boundary obstruction, reducing all
possible supports to the certified families, interpreting the remaining
finite certificates, and proving permanence remain separate links. The
generic support-partition work belongs to companion modules in this
checkpoint. No census count or class verdict changes here.

Development verification is recorded in
`../development/ProfileAActualMeans/verification.json`, using
`../check_module.py` with the new dependencies `ProfileARealization` and
`ResidentMeanAE` explicitly supplied.
