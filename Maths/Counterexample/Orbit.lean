import Maths.Counterexample.Certificate
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! The first connecting orbit can be written explicitly. The state vector uses
zero-based indices. Species 4 grows logistically, with all other coordinates fixed. -/

namespace Maths.Counterexample

open Filter Topology

noncomputable def firstOrbit (t : ℝ) : State := ![7/3, 0, 2/3, Real.sigmoid t, 0, 1]

/-- A complete orbit of the actual six-dimensional vector field with the
specified backward and forward limits, lying on the boundary at all times. -/
def BoundaryConnection (a b : State) : Prop :=
  ∃ x : ℝ → State,
    (∀ t i, HasDerivAt (fun s => x s i) (field (x t) i) t) ∧
    (∀ t, (∀ i, 0 ≤ x t i) ∧ ∃ i, x t i = 0) ∧
    Tendsto x atBot (𝓝 a) ∧ Tendsto x atTop (𝓝 b)

theorem first_connection : BoundaryConnection (cycleNode 0) (cycleNode 1) := by
  refine ⟨firstOrbit, ?_, ?_, ?_, ?_⟩
  · intro t i
    fin_cases i <;> norm_num [firstOrbit, field, growth, Matrix.cons_val_succ] <;>
      first | exact Real.hasDerivAt_sigmoid t | exact hasDerivAt_const _ _
  · intro t
    refine ⟨?_, 1, rfl⟩
    intro i
    fin_cases i <;> norm_num [firstOrbit, Matrix.cons_val_succ] <;>
      exact Real.sigmoid_nonneg _
  · apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i <;> first
      | exact Real.tendsto_sigmoid_atBot
      | exact tendsto_const_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i <;> first
      | exact Real.tendsto_sigmoid_atTop
      | exact tendsto_const_nhds

end Maths.Counterexample
