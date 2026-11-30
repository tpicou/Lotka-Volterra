# Profile A for arbitrary coefficient realizations

`Maths/SixSpeciesClassification/ProfileARealization.lean` closes the parameter-extraction
gap identified in the preceding checkpoint. It also composes the extraction,
positive-equilibrium normalization, physical-face transport and local exclusion.
The primary result is `ProfileARealization.exclusion`.

`RealizesCanonical B` asserts the exact signs and zeros of canonical key
`1c9530a20:140500800`, using the finite sign interpretation already checked
in `ProfileACanonical`. Its diagonal entries are necessarily negative.
The matrix `B` is otherwise arbitrary: none of its entries is assumed to
have been supplied using the earlier twelve parameter names.

The explicit `extractedParameters` first pulls both matrix indices into
displayed order and reads the twelve prescribed entries, negating the five
inhibitory magnitudes. Positivity follows from the actual entry signs.
`normalized_parametrization` proves that every such matrix with diagonal
equal to minus one is exactly `canonicalMatrix` of its extracted positive
parameters, checking all36 entries including the required zeros.

For an arbitrary compatible original matrix and a positive vector q,
`normalizedParameters B q` applies this extraction to the previously defined
normalized interaction matrix. `normalized_representation` proves its
positivity and exact matrix equality. If q is an actual positive equilibrium
for the original intrinsic vector r, `original_growth_identity` identifies
the actual original per-capita growth with canonical growth in coordinates
`x_i/q_i`, multiplied by the retained positive species speed `-B_ii*q_i`.
The generic growth expression is definitionally the project's six-species
`Counterexample.perCapita`.

`FacePhysical B r mask x` is expressed directly in original populations and
the original growth law: absent coordinates vanish, resident coordinates
are positive, and resident growth is zero. `physical_normalization` proves
equivalence with the canonical physical face at the normalized population.
It supplies both directions, without assuming any missing-species invasion
sign or treating row rescaling as a global time change.

`Mixture B r` has canonical source alternatives49/57/51, fixed faces43/46,
and terminal alternatives28/60/29. Each alternative triple has nonnegative
normalized weights. Only positive-weight alternatives must be physical;
the fixed faces always are. Coordinate normalization commutes with both
actual population averages. `Saturated` assumes four positive block masses
and the six actual original weighted growth inequalities. Its canonical
counterpart is constructed by factoring out the same positive speed within
each species row, after summing the communities.

The final theorem accepts arbitrary B,r,q, exact canonical signs, q>0 and
the actual equilibrium equations, plus this original physical mixture and
its six nonpositive growth rows. It derives False by the already checked
canonical exclusion. Thus all49 specified local physical-face families are
excluded for every compatible original coefficient realization admitting
a positive equilibrium. No normalized-entry formula, reduced resident
identity, desired comparison or missing-growth sign is an input.

The theorem still begins with the specified physical-face mixture. It does
not construct such a mixture from every boundary invariant measure or
failure of permanence, prove exhaustive root/support coverage, interpret
the residual finite certificates, or establish the dynamical permanence
conclusion. Relabeling an arbitrary presented sign matrix to this particular
canonical key is also a separate input layer. No class verdict or census
count changes in this formalization checkpoint.

Development compilation and kernel replay use `../check_module.py` with
module `Maths.SixSpeciesClassification.ProfileARealization`; the source/object/log
receipt is `../development/ProfileARealization/verification.json`.
