import Maths.SixSpeciesClassification.InvariantResidentCore
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! An invariant finite measure carried by the basin of a closed attractor
is carried by the attractor itself. Poincare recurrence removes transients. -/
namespace Maths.SixSpeciesClassification.InvariantAttractorMass
open Set Filter Function Topology MeasureTheory
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem ae_mem_of_attraction (μ : Measure X) [IsFiniteMeasure μ]
    (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (invariant : MeasurePreserving (F 1) μ μ)
    (C : Set X) (hC : IsClosed C) (hne : C.Nonempty)
    (attracts : ∀ᵐ x ∂μ, ∀ O, IsOpen O → C ⊆ O →
      ∀ᶠ t : ℝ in atTop, F t x ∈ O) : ∀ᵐ x ∂μ, x ∈ C := by
  have bound (n : ℕ) : ∀ᵐ x ∂μ, Metric.infDist x C ≤ 1 / ((n:ℝ)+1) := by
    let ε : ℝ := 1 / ((n:ℝ)+1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have eventual : ∀ᵐ x ∂μ, ∀ᶠ t : ℝ in atTop, -ε ≤ -Metric.infDist (F t x) C := by
      filter_upwards [attracts] with x hx
      have he := hx {z | Metric.infDist z C < ε}
        (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
        (fun z hz => by change Metric.infDist z C < ε; rw [Metric.infDist_zero_of_mem hz]; exact hε)
      exact he.mono (fun t ht => neg_le_neg (le_of_lt ht))
    have h := InvariantResidentCore.ae_lower_of_eventually_flow μ F h0 hadd invariant
      (fun x => -Metric.infDist x C) (Metric.continuous_infDist_pt C).neg.measurable (-ε) eventual
    simpa only [neg_le_neg_iff] using h
  have all : ∀ᵐ x ∂μ, ∀ n : ℕ, Metric.infDist x C ≤ 1 / ((n:ℝ)+1) := ae_all_iff.mpr bound
  filter_upwards [all] with x hx
  apply (hC.mem_iff_infDist_zero hne).mpr
  apply le_antisymm _ Metric.infDist_nonneg
  exact le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall hx)

end
end Maths.SixSpeciesClassification.InvariantAttractorMass
