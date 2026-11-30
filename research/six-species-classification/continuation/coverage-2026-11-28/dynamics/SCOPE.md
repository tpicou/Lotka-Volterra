# Constructed compact dynamics and boundary repulsion

This part of the checkpoint adds five modules. None asserts unconditional
profile A permanence or changes a sign-class verdict.

## Actual compact flow

`Maths.SixSpeciesClassification.CompactBoxFlow.exists_model` constructs the flow on
the box `0 <= x <= U` for an arbitrary continuously differentiable vector
field on six-dimensional real population space. Its inputs are:

- `U >= 0`;
- the vector field's ith coordinate is zero on the lower ith face;
- the vector field's ith coordinate is nonpositive on the upper ith face.

The proof clips the vector field to the box, obtains bounded Lipschitz
trajectories on every finite interval, glues them by uniqueness, and proves
that clipping is inactive along each trajectory starting in the box. The
result is a jointly continuous semiflow with the actual vector field,
identity at time zero, and the nonnegative-time composition law. Its
negative-time extension is constant at time zero. It satisfies the ODE at
strictly positive times; no differentiability of the clamped flow at zero
is claimed.

The returned `Model.agrees` identifies every supplied classical forward
solution with this constructed flow when they have the same initial state
in the box. The supplied solution need not be assumed to stay in the box.
`forward_unique` establishes uniqueness directly from smoothness and the
compact images of finite trajectory intervals. This agreement interface
also applies to a time-shifted solution after an independently proved
entry into the box.

`exists_model` does not assume a flow, invariant measure, invariant box
statement, or desired asymptotic conclusion. The two coordinate-face
inequalities are the elementary algebraic obligations it consumes.

## Boundary invariant means to persistence

`BoundaryRepulsion.flow_persistence_of_boundary_means` proves a uniform
eventual positive lower bound for a continuous nonnegative function V on
a given compact metric semiflow. Its actual dynamical input is the exact
multiplier identity

    V(F(t,x)) = V(x) exp(integral_0^t g(F(s,x)) ds).

The bounded continuous growth observable g must have strictly positive mean
against every invariant probability on the whole zero boundary `V = 0`.
The proof constructs the restricted compact boundary semiflow, applies the
existing occupation-measure theorem to obtain one positive orbit block,
extends expansion to a small sublevel by compactness, and proves uniform
eventual escape and a positive return bound for all initially positive
V. A bounded growth loss between successive sampled times extends the
estimate to every sufficiently late real time. The lower bound is chosen
before the initial state; the entry time may depend on that state.

`monomial_persistence_of_boundary_block` derives the exact multiplier from
the actual population ODE for natural-weight products. No multiplier is
assumed in that theorem. `coordinates_of_monomial` turns a lower bound on
a monomial with every weight positive into one common coordinate lower
bound in the compact ambient space.

This is a sufficient criterion using ONE observable on the entire boundary.
It does not justify replacing a local recurrent-component or Morse
argument by a global weighted-growth condition. The current profile A
local exclusion has not been shown here to imply this mean hypothesis.
Different weights on different recurrent boundary components still need
their own assembly theorem. The proof also does not assert that every
boundary invariant distribution is concentrated on equilibria.

## Original solutions and the literal permanence conclusion

`ProfileAFlowExistence.exists_positive_solution` now constructs an actual
original-coefficient solution for every positive initial state of every
profile A realization. Its derivative at time zero is included. The proof
uses the original unclamped trajectory supplied by `box_solutions`, not
the compact semiflow's nondifferentiable negative-time extension. A more
general theorem constructs nonnegative solutions for any positive-arc
ranked matrix with negative diagonal. Uniqueness is proved for all forward
times, without asserting equality of unrestricted negative extensions.

`ProfileAPermanenceCriterion.permanent_of_absorbing_boundary_block` reaches
the literal `Maths.Counterexample.Permanent B r` definition. It consumes one
actual absorbing compact model and a common positive natural-weight
boundary block. It derives, in order, monomial persistence, one coordinate
lower bound, transfer to every supplied original trajectory after entry,
and one constant satisfying both the lower and reciprocal upper bounds of
the existing permanence definition. No coordinate lower bound is an input.

The profile A corollary invokes the proved absorbing-model construction.
Its explicit certificate premise supplies a positive boundary block for
every candidate positive box/model, which suffices for the constructed
choice. The preceding theorem only needs a block for one absorbing model.
The corollary does NOT assert that its certificate premise follows from
profile A's local exclusion or that it holds for every profile A realization.
In particular the unresolved local/Morse and root-coverage work remains.

## Actual invariant probability and one literal root

`ProfileAActualRoot.invariant_root_escape_positive` applies the literal finite root
consumer directly to an invariant probability of the constructed original
flow. It derives every physical resident equation from the actual population
ODE and reconstructs every original growth integral. Its conclusion is a
strictly positive actual mean growth rate in at least one species.

The theorem retains two visible root-specific obligations: the advertised
selected escape signs must hold at actual physical faces, and all exact support
cells outside that root's scope must have zero mass. This is an actual-flow
application of one root, not a proof that every dynamically relevant
invariant probability reduces to some listed root.
The `invariant_root_positive` corollary also accepts the stronger full
strict-bit interpretation, whose unused signs are unnecessary for the
primary theorem.

## Verification

`check_module.py` builds each new module against the previously checked
measure checkpoint, validates every reused project object against that
checkpoint copy, and kernel-replays the new module. The root integration
performs the complete project source guard, transitive axiom audit,
negative controls, and combined replay separately. Cached dependencies
are reused; these development checks do not claim a fresh rebuild of all
dependencies.

Run from the repository root:

    py -3.12 -B research/six-species-classification/continuation/coverage-2026-11-28/dynamics/check_module.py CompactBoxFlow
    py -3.12 -B research/six-species-classification/continuation/coverage-2026-11-28/dynamics/check_module.py BoundaryRepulsion

The three profile-specific additions are compiled through the root checkpoint
`check_module.py`, which includes the new compact-flow dependencies in its
shared development overlay. Their receipts are
`../development/ProfileAFlowExistence/verification.json`,
`../development/ProfileAPermanenceCriterion/verification.json`, and
`../development/ProfileAActualRoot/verification.json`.

## Next dynamical theorem: proposed and unproved

The smallest useful componentwise persistence contract keeps the actual
compact semiflow and population ODE above. Write `X0` for the union of the
zero-coordinate faces and `X+` for the states with every population positive.
Supply finitely many disjoint compact isolated invariant sets `M a` forming
a Morse decomposition of the maximal invariant subset of `X0`: every
complete boundary orbit outside these sets has its past and future limit
sets in two different members, ordered by a fixed strict finite order.
Here a complete orbit is a map on all real times satisfying the forward
semiflow law; the clamped negative-time extension of `Model.flow` is not
such an orbit.

For each member independently, supply positive natural weights `q a i`
and a time `T a > 0` such that

    integral_0^(T a) sum_i q a i * g_i(F(t,z)) dt > 0

for every `z` in `M a`. The desired conclusion is one `eta > 0` such that
every start in `X+` eventually has every population at least `eta` at all
later times. The weights and times may differ between members. This is a
proposed theorem contract, not a theorem proved in this checkpoint. In
particular its hypotheses require an actual decomposition of complete
boundary dynamics, not merely an acyclic graph of feasible equilibria.

The first smaller lemma would turn the positive block on one `M a` into
exclusion of positive orbits whose distance to `M a` tends to zero. Block
continuity gives expansion in a neighbourhood; a positive monomial cannot
expand indefinitely while bounded on the compact state space. A local
invariant-mean hypothesis can supply this block by the existing occupation
argument restricted to `M a`. The further step from these local exclusions
and the ordered decomposition to a uniform lower bound remains unproved.

`InvariantAverage.exists_block_of_resident_bounds` does not supply that
further step. It assumes closed disjoint forward-invariant resident pieces
and approach to their union, and uses the SAME growth observable on every
piece. Its recurrence and invariant-probability restriction arguments are
reusable, but they do not assemble different local weight vectors. The old
`Counterexample.BoundaryTransfer` lemmas prove attraction under contraction;
the old `BoundaryChain` construction is tied to its particular witness.
Neither supplies a general Morse persistence theorem.

The written argument in `research/six-species-classification/proofs/boundary-measures.typ`
identifies the missing construction. Proper-face induction needs resident
compact attractors and their isolation, boundary limits for infeasible
faces, and strict gained-species and nonpositive lost-species signs on
actual connections. The zero-invasion case uses a Schur-complement
P-matrix argument and a separating positive vector. Compact omega-limit
sets, internal chain transitivity, and compact Morse intervals then turn
facet decompositions into the recurrent component graph. No generic Lean
Morse or chain-transitivity API for these steps is supplied by the project.
The manuscript invokes Patel--Schreiber for componentwise persistence,
Hirsch--Smith--Zhao for chain transitivity, and Moeckel for Morse intervals;
those invocations remain written arguments here.

A second route can use the existing root consumer without first producing
component weights. Failure of uniform persistence must produce a compact
internally chain-transitive boundary set `K` and an invariant probability
carried by `K` whose growth integrals are all nonpositive.
`EndpointGrowth.exists_segment_measure` already proves the mean
inequalities once the long positive return segments with sublinear initial
logs are supplied. It does not construct `K`, those segments, or their
localization to one actual recurrent component. The facet connection graph
must then imply a literal root's support scope and escape signs before
`ProfileAActualRoot.invariant_root_escape_positive` gives a contradiction.
This route still requires the proper-face and recurrent-component
construction; global invariant mixtures cannot substitute for it.

An adjacent algebraic step is now short: combine
`ProfileAPrincipalMinors.original_principal_positive` with
`PrincipalGrowth.saturated_unique` to show that each proper physical face
equilibrium has a strictly positive invader when the full equilibrium is
positive. Nonsingular principal blocks also identify each physical resident
mean with its unique face equilibrium. Neither implication constructs
resident dynamics, graph completeness, or uniform persistence by itself.
