# Almost-everywhere resident mean theorem

New module: `Maths.SixSpeciesClassification.ResidentMeanAE` (seven public theorems).
The old resident and normalization modules remain unchanged.

`regularized_rate_zero` defines the bounded continuous observable
`log(v+epsilon)` and rate `[v/(v+epsilon)]*g`, for epsilon>0. The actual
population ODE supplies its derivative. The existing invariant-observable
theorem then proves zero mean regularized growth.

`resident_rate_zero` takes epsilon_n=1/(n+1). Nonnegativity of v gives
`|[v/(v+epsilon_n)]*g|<=|g|`; the bound is integrable because g is bounded
and the measure is a probability. Almost-everywhere positivity of v makes
the regularized growth converge almost everywhere to g. The library's
dominated convergence theorem gives `integral g=0`.

The assumptions are explicit: compact metrizable second-countable Borel X;
a probability measure; jointly continuous F with F(0,x)=x and measure
preservation for times in [0,1]; continuous v>=0 on all X; v>0 almost
everywhere for that probability; bounded continuous g; and the actual
population derivative v'=v*g for every x and t in (0,1). There is no
uniform positive lower bound for v, no logarithm-integrability assumption,
and no assumption that v is positive at every point of the measure's
topological support. No ergodicity is required.

`mean_positive` and `mean_absent` use almost-everywhere positivity and
absence, respectively. `resident_equation_at_mean` combines the new result
with the existing affine-growth integration identity to obtain the actual
resident equilibrium equation at the mean vector.

`resident_equation_at_mean_with_speeds` retains positive species-dependent
speeds in the actual population ODE. It cancels a speed only after deriving
the corresponding zero mean rate. `physical_mean_equilibrium_with_speeds`
then gives positive resident means, zero absent means and all resident
equilibrium equations for any supplied coordinate-pure mask S.

The stable application interface is:

```
physical_mean_equilibrium_with_speeds
  mu F hF h0 hinv B r speed v S
  hspeed hnonneg hresident habsent hode
```

Here `hnonneg` states `forall i x, 0<=v i x`; resident positivity and absent
zero are almost-everywhere assertions under mu; the ODE remains a pointwise
assertion on the same compact ambient X. The output is exactly the old
physical-mean bridge's resident/absent pair. The ambient domain may contain
smaller faces, and need not be replaced by a noncompact exact-support cell.

The new module does not construct the coordinate-pure probability from an
arbitrary invariant measure. Support-cell invariance, normalized restricted
probabilities and finite measure decomposition belong to the separate
partition module. Nor does this result provide a global compact absorbing
set, exhaustive canonical/support coverage or the final permanence theorem.
It strengthens the previously conditional resident-mean step, without
asserting a unit-speed flow equivalence.

Native compilation and kernel replay use `../check_module.py`; their receipt
is `../development/ResidentMeanAE/verification.json`. The local verification
receipt binds that record, the final source and this exact scope. The final
integrated axiom audit is handled by the parent.
