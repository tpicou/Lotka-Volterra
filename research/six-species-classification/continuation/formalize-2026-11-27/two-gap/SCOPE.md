# Source-terminal and row-one Lean formalization

The new modules are `Maths.SixSpeciesClassification.SourceTerminalCompensation`
(13 theorems) and `Maths.SixSpeciesClassification.RowOneExtension` (7 theorems).
Their local compilation, kernel replay and transitive standard-axiom audits
are recorded in `lean-stage/verification.json` and
`lean-stage-row-one/verification.json`. The independent verifier is
`lean_check.py`; invoke it with Python UTF-8 mode and optionally the argument
`RowOneExtension`. Existing dependency caches are read-only. The receipts
bind the new sources and the prior dependency source/object hashes. Global
root import, source checks and integrated audit belong to parent integration.

## Combined source-terminal theorem

The mathematical source is
`../../advance-2026-11-27/two-gap/SOURCE-TERMINAL-PROOF.md`.

- `original_loss_positive` derives D>0 from the **original** saturated row5,
  positive middle resident w, and J=lw-D. It does not assume J>0.
- `physical_terminal_signs` obtains L>0 from the actual terminal resident,
  then R0>0 from L=lR0-Dri, then J>0 from R0J-DB=wL.
  `upper_sign_order` composes the entire noncircular argument.
- `terminal_mass_reduction` formalizes replacing terminal58 mass by56 and
  subtracting q times that mass at28, where Hq=aI0. The original row0
  establishes positivity of the remaining28 mass. The theorem proves the
  transformed rows0,1,2 directly, retaining the extra positive-source term
  mI0. Either terminal mass may be zero. `reduced_fifth_row` is separate and
  requires the previously proved nonnegative J; the lower branch never
  needs it.
- `normalized_source_bounds` derives the strict source bounds from the
  changed resident equations, permitting the weak source-invasion boundary
  Btail=0. These include r>p delta, N>pR, alpha>fW, alpha>pR, p<1, A>0 and
  R0<p(1-u).
- `restored_terminal_gap_from_residents` derives reff N>R0 L from the
  positive source square gap, N>R0 and the actual definitions of reff,L,R0.
  It uses the positive identity with D[mu(N-R0)+AR0]; it never assumes the
  generally unavailable inequality L<R0.
- `upper_comparison` combines the terminal equation, including +mu J,
  with that restored comparison and the source bounds to prove
  alpha G>R0(G+C).
- `lower_source_comparison` proves bWG>CH from the source and middle
  equalities; `lower_gap` proves the strict lower separating polynomial.
  `lower_cone_bound` independently eliminates the four weighted row
  inequalities, and `lower_branch_exclusion` contradicts that bound.
- `upper_branch_exclusion` derives the square gap using `TwoGap`, then the
  restored terminal comparison, the full upper row comparison, and the
  five-term strict terminal gap. It derives the contrary necessary cycle
  bound from the four reduced weighted rows using `RowFiveCompensation`.
  The branch includes delta=1 and nonnegative optional coefficients.

The two branch exclusions use scalar signs, resident identities and reduced
row inequalities explicitly listed in their theorem statements. They are
not Lean statements quantifying over the original six-by-six matrix or the
seventeen guarded support families. The literal matrix-to-scalar derivation,
physical source3/7/11 separation, all initial row0/1/2/4 sign deductions,
the proof that the listed face families cover every relevant scanner root,
and application of these lemmas to each canonical case remain in the exact
audited proof/replay layer. In particular the lower exclusion receives
F<I0 (the consequence of delta<=1) explicitly. Some source/core comparisons
are separate Lean lemmas rather than one fully instantiated end-to-end
matrix theorem.

## Previous row-one extension

The mathematical source is
`../../innovate-2026-11-27/ROW-ONE-PROOF.md`.

- `source_eleven_population_sum` obtains sigma+Y>0 from
  D2(sigma+Y)=hA11+Qu11+iC11, without assuming Y positive.
- `middle_input_positive` uses actual positive residents to prove the new
  face28 invasion coefficient is positive for all p,q>=0.
- `invasion_and_displacement` first forces F>0 from the saturated row1,
  then proves x>u from the resident difference. `source_eleven_sign_order`
  composes these implications with the population-sum identity.
- `source_three_compression` turns the optional source7 row3 inequality
  into the exact source bound used by the elimination.
- `source_gain` obtains the strict source gain from the displacement
  identity, covering both source3 (residual1+X) and source11 (residual y).
- `reduced_cone_exclusion` composes the actual resident product identity,
  the two geometric terminal comparisons, the source gain, and all four
  weighted saturation rows to derive False. Its product and weight lemmas
  are the already verified `RowFiveCompensation` results.

The earlier deductions M>0, IT>0, J>0 and the strict determinant margin,
literal matrix formulas, canonical profile bindings, and complete coverage
of the 22 newly closed classes remain exact-verified outside this module.
This module formalizes the changed population comparison and ensuing
algebraic exclusion, not a new end-to-end classification theorem.
