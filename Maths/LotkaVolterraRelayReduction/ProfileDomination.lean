import Maths.LotkaVolterraRelayReduction.CatalogueWeights
import Maths.LotkaVolterraRelayReduction.CycleNonpermanence

/-! Convex comparison of boundary invasion profiles. Species outside the target may receive weight zero. -/
namespace Maths.LotkaVolterraRelayReduction.ProfileDomination
variable {I J : Type*} [Fintype I] [Fintype J]
variable (source : J → I → ℝ) (reduced : I → ℝ)

def Dominates := ∃ mix : J → ℝ, (∀ j, 0 ≤ mix j) ∧ ∑ j, mix j = 1 ∧
  ∀ i, ∑ j, mix j * source j i ≤ reduced i

/-- A coordinatewise convex comparison transfers every nonnegative weighted lower bound. -/
theorem weighted_margin (h : Dominates source reduced) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m : ℝ) (old : ∀ j, m ≤ ∑ i, w i * source j i) : m ≤ ∑ i, w i * reduced i := by
  obtain ⟨mix, pos, total, le⟩ := h
  calc
    m = ∑ j, mix j * m := by rw [← Finset.sum_mul, total, one_mul]
    _ ≤ ∑ j, mix j * ∑ i, w i * source j i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (old j) (pos j)
    _ = ∑ i, w i * ∑ j, mix j * source j i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ ≤ ∑ i, w i * reduced i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i)

/-- A strictly larger source lower bound is an exact obstruction to any such mixture. -/
theorem separator (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (m : ℝ)
    (old : ∀ j, m ≤ ∑ i, w i * source j i) (gap : ∑ i, w i * reduced i < m) :
    ¬ Dominates source reduced := fun h => (not_lt_of_ge (weighted_margin _ _ h w hw m old)) gap

end Maths.LotkaVolterraRelayReduction.ProfileDomination

namespace Maths.LotkaVolterraRelayReduction.Catalogue
open WeightMargin

/-- At the origin of the first N1 face the retained profile, extended
by zero at the pivot, dominates the source origin despite a negative lift. -/
theorem N1_origin :
    SampleN1.source1Order = ![0,1,3,5,2] ∧
    SampleN1.liftSlot 0 = 0 ∧
    -SampleN1.source1.r 0 / SampleN1.source1.A 0 0 = -1339 ∧
    SampleN1.source1.r = ![-1339,-1678,1693,797,174] ∧
    SampleN1.reduced1.r = ![-1678,44541,797,174] ∧
    ∀ i, SampleN1.source1.r i ≤ ((0 : Fin 5).insertNth 0 SampleN1.reduced1.r : Fin 5 → ℚ) i := by
  decide +kernel

theorem N1_transfer (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (SampleN1.source1.r i : ℝ)) ≤
      ∑ j : Fin 4, w ((0 : Fin 5).succAbove j) * (SampleN1.reduced1.r j : ℝ) := by
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr (N1_origin.2.2.2.2.2 i)) (hw i))
  refine le.trans ?_
  rw [Fin.sum_univ_succAbove _ (0 : Fin 5)]
  simp

theorem printed_origin :
    Sample2088412.source1Order = ![0,1,3,5,2] ∧
    Sample2088412.liftSlot 0 = 0 ∧
    -Sample2088412.source1.r 0 / Sample2088412.source1.A 0 0 = -1339 ∧
    Sample2088412.reduced1.r = ![-12390,44541,797,174] ∧
    Sample2088412.source1.weight = ![1,513/8,16,327415/3188,0] ∧
    (∑ j : Fin 4, Sample2088412.source1.weight ((0 : Fin 5).succAbove j) *
      Sample2088412.reduced1.r j) = 1 := by decide +kernel

/-- The same data give both ordered cycles, the attained margin, and
failure of whole-system permanence for both coefficient pairs. -/
theorem seven_end_to_end (i : Fin 7) :
    let d := catalogueModel i
    d.Verified ∧ OriginalWeightsWork d (catalogueSlots i) ∧
    ¬ Maths.LotkaVolterra.Permanent (fun j k => (d.source.A j k : ℝ)) (fun j => (d.source.r j : ℝ)) ∧
    ¬ Maths.LotkaVolterra.Permanent (fun j k => (d.reduced.A j k : ℝ)) (fun j => (d.reduced.r j : ℝ)) := by
  have pair := all_seven i
  have margin := seven_original_weights i
  exact ⟨pair, margin.1,
    CertifiedCycle.Geometry.not_permanent_of_cycle (by decide : 5 < 6) pair.2.1,
    CertifiedCycle.Geometry.not_permanent_of_cycle (by decide : 4 < 5) margin.2⟩

end Maths.LotkaVolterraRelayReduction.Catalogue
