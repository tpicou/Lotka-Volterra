# Positive-equilibrium normalization

Module: `Maths.SixSpeciesClassification.PositiveEquilibriumNormalization`.

The module works for an arbitrary finite species type, not only six species.
Given coefficients B, intrinsic growth r, a strictly positive equilibrium q,
and strictly negative diagonal coefficients, it defines

```
u_i = x_i / q_i,
d_i = -B_ii q_i > 0,
C_ij = B_ij q_j / d_i,
rho_i = -sum_j C_ij,
g_norm(u)_i = sum_j C_ij (u_j-1).
```

Its 26 theorems establish:

- The coordinate maps u=x/q and x=q*u are inverse; q maps to the all-one
  vector. Zero, positive and nonnegative populations are preserved.
- The diagonal of C is minus one, and negative, positive and zero
  coefficient signs are preserved exactly, including diagonal entries.
- Normalized per-capita growth is rho+C*u, with growth zero at the
  all-one state. The original intrinsic growth follows from the equilibrium
  equations, and the exact growth identity is
  `g_original(x)_i = d_i * g_norm(x/q)_i`.
- Resident zero-growth equations and entire prescribed physical supports
  (positive residents, zero absent populations, zero resident growth)
  transfer in both directions.
- The vector fields satisfy
  `field_original(x)_i/q_i = u_i*d_i*g_norm(u)_i`.
  `ode_derivative_iff` proves the corresponding coordinatewise derivative
  equivalence at every time, in both directions; `ode_on_iff` lifts it to
  any specified time set.
- Finite weighted growth sums satisfy the same row-speed identity. The
  weights need not be normalized or positive for this identity, so it
  applies in particular to the positive saturated mixtures used later.
  Componentwise nonpositive weighted growth is equivalent in the two
  normalizations.
- The same fixed-speed identity holds for integrals, and zero or
  nonpositive mean growth transfers in both directions. These are purely
  normalization identities; the module does not assert invariant-measure
  existence or a boundary-measure decomposition. The integral theorems
  use Lean's total Bochner integral conventions, without additional
  integrability assumptions; in applications integrability follows from
  the separately supplied compact continuous setting.

`growth_fin_six` identifies the generic per-capita definition exactly with
`Maths.Counterexample.perCapita`, used by the existing permanence definition.
The module also imports the resident-mean infrastructure for its integral
identity; it does not duplicate the invariant-measure resident theorem.

## Precise dynamical boundary

The normalized ODE is **du_i/dt = u_i*d_i*g_norm(u)_i** at the original time
parameter. The positive diagonal speed vector d is retained everywhere in
the ODE theorems. No theorem identifies this system's flow with the
unit-speed system du_i/dt=u_i*g_norm(u)_i, and no arbitrary row rescaling
is claimed to preserve trajectories or permanence. The sign/equilibrium/
saturated-growth transfers are valid because each fixed species row is
multiplied by its own positive constant across all compared communities.

The derivative equivalence is a solution-level coordinate statement. It
does not construct a global flow or prove a uniqueness theorem, compact
invariant-set transport, permanence equivalence, exhaustive face coverage,
or a classification result. Those are separate connection obligations.

## Verification

The parent's pinned compilation helper is
`../check_module.py Maths.SixSpeciesClassification.PositiveEquilibriumNormalization`.
Its build and kernel receipt lives at
`../development/PositiveEquilibriumNormalization/verification.json`.
The local normalization receipt binds this scope document and the frozen
source to that verified object. Global imports and the integrated axiom
audit are handled by parent integration; no global files or historical
proofs were edited by this task.
