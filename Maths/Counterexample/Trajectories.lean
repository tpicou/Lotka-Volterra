import Maths.Counterexample.Certificate
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Local existence and preservation of the initial support for the concrete vector field. -/

open Set Filter MeasureTheory Topology

namespace Maths.Counterexample

/-- A differentiable forward solution in coordinates. The curve extends
across time zero so that its two-sided derivative at zero is specified. -/
def ForwardSolution (x : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t

theorem smooth_field : ContDiff ℝ 1 field := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [field, growth] <;> fun_prop

theorem local_solution (z : State) :
    ∃ x : ℝ → State, x 0 = z ∧ ∃ ε > (0 : ℝ),
      ∀ t ∈ Ioo (0 - ε) (0 + ε), HasDerivAt x (field (x t)) t :=
  smooth_field.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0

/-- A population on any forward solution is its initial value times a strictly
positive factor. This includes initial values on a coordinate hyperplane. -/
theorem forward_coordinate_factor {x : ℝ → State} (hx : ForwardSolution x)
    (i : Fin 6) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ x t i * c = x 0 i := by
  let g := fun s : ℝ => growth (x (max 0 s)) i
  have hcont : ContinuousOn x (Ici 0) := by
    intro s hs
    exact (continuousAt_pi.mpr (fun j => (hx s hs j).continuousAt)).continuousWithinAt
  have hc : Continuous (fun s : ℝ => x (max 0 s)) :=
    hcont.comp_continuous (continuous_const.max continuous_id) (fun s => show (0 : ℝ) ≤ max 0 s from le_max_left 0 s)
  have hg₀ : Continuous (fun z : State => growth z i) := by
    fin_cases i <;> simp [growth, Matrix.cons_val_succ] <;> fun_prop
  have hg : Continuous g := hg₀.comp hc
  let v := fun s : ℝ => Real.exp (-(∫ u in (0 : ℝ)..s, g u))
  have hv (s : ℝ) : HasDerivAt v (-g s * v s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    simpa [v, mul_comm] using hi.neg.exp
  have hp (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun u => x u i * v u) 0 s := by
    convert (hx s hs i).mul (hv s) using 1
    simp [g, max_eq_right hs, field]
    <;> ring
  refine ⟨v t, Real.exp_pos _, ?_⟩
  have heq := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun u => x u i * v u)
    (fun s hs => (hp s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hp s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simpa [v] using heq

theorem forward_support {x : ℝ → State} (hx : ForwardSolution x)
    (i : Fin 6) {t : ℝ} (ht : 0 ≤ t) :
    (x t i = 0 ↔ x 0 i = 0) ∧ (0 < x t i ↔ 0 < x 0 i) := by
  obtain ⟨c, hc, h⟩ := forward_coordinate_factor hx i ht
  rw [← h]
  simp [hc.ne', mul_pos_iff_of_pos_right hc]

end Maths.Counterexample
