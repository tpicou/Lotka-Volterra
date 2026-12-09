import Maths.LotkaVolterraObstructions.Semiflow
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! Complete boundary orbits of the actual relay vector field. -/
namespace RelayChain.Family
open Filter Topology
noncomputable section

def BoundaryConnection {m : ℕ} (a b : State m) : Prop :=
  ∃ x : ℝ → State m, (∀ t, HasDerivAt x (field (x t)) t) ∧
    (∀ t, 0 ≤ x t ∧ ∃ i, x t i = 0) ∧
    Tendsto x atBot (𝓝 a) ∧ Tendsto x atTop (𝓝 b)

private def firstCore (t : ℝ) : Core := ![7/3,0,2/3,Real.sigmoid t,0]

/-- Every relay is constant on this connection because species 2 is absent.
Species 4 follows the scalar logistic equation from 0 to 1. -/
theorem first_connection (m : ℕ) : BoundaryConnection (node m 0) (node m 1) := by
  let x := fun t => lift m (firstCore t)
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro t
    apply hasDerivAt_pi.mpr
    intro i
    cases i with
    | inl j =>
      simp only [x, field, rate_lift_core]
      fin_cases j <;> norm_num [lift, firstCore, coreRates] <;>
        first | exact Real.hasDerivAt_sigmoid t | exact hasDerivAt_const _ _
    | inr j =>
      simp [x, field, rate_lift_relay, lift, firstCore]
      exact hasDerivAt_const _ _
  · intro t
    refine ⟨?_, .inl 1, rfl⟩
    intro i
    cases i with
    | inl j =>
      fin_cases j <;> norm_num [x, lift, firstCore]
      exact Real.sigmoid_nonneg _
    | inr j => simp [x, lift, firstCore]; positivity
  · apply tendsto_pi_nhds.mpr
    intro i
    cases i with
    | inl j =>
      fin_cases j <;> first | exact Real.tendsto_sigmoid_atBot | exact tendsto_const_nhds
    | inr j => exact tendsto_const_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    cases i with
    | inl j =>
      fin_cases j <;> first | exact Real.tendsto_sigmoid_atTop | exact tendsto_const_nhds
    | inr j => exact tendsto_const_nhds

end
end RelayChain.Family

#print axioms RelayChain.Family.first_connection
