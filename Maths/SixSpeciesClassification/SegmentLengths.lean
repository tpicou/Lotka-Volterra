import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Positive diverging segment lengths that dominate an arbitrary finite
family of moving initial data. No boundedness or regularity is assumed. -/
namespace Maths.SixSpeciesClassification.SegmentLengths
open Filter
open scoped Topology
noncomputable section
variable {ι : Type*} [Fintype ι]

def length (L : ι → ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ)+1) * (1 + ∑ i, |L i n|)

theorem length_positive (L : ι → ℕ → ℝ) (n : ℕ) : 0 < length L n := by
  unfold length
  positivity

private theorem length_lower (L : ι → ℕ → ℝ) (n : ℕ) :
    (n : ℝ)+1 ≤ length L n := by
  have hsum : 0 ≤ ∑ i, |L i n| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  unfold length
  nlinarith [show (0:ℝ) ≤ n by positivity]

theorem length_tendsto_atTop (L : ι → ℕ → ℝ) :
    Tendsto (length L) atTop atTop := by
  apply tendsto_atTop_mono (fun n : ℕ => (by linarith [length_lower L n] : (n:ℝ) ≤ length L n))
  exact tendsto_natCast_atTop_atTop

private theorem normalized_abs_bound (L : ι → ℕ → ℝ) (i : ι) (n : ℕ) :
    |(length L n)⁻¹ * L i n| ≤ ((n:ℝ)+1)⁻¹ := by
  classical
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hsum : |L i n| ≤ ∑ j, |L j n| :=
    Finset.single_le_sum (f := fun j => |L j n|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hnum : |L i n| ≤ 1 + ∑ j, |L j n| := by linarith
  calc
    |(length L n)⁻¹ * L i n| = |L i n| / length L n := by
      rw [abs_mul,abs_inv,abs_of_pos (length_positive L n),div_eq_mul_inv,mul_comm]
    _ ≤ 1 / ((n:ℝ)+1) := by
      apply (div_le_div_iff₀ (length_positive L n) hn).mpr
      simpa only [one_mul,length,mul_comm] using mul_le_mul_of_nonneg_right hnum hn.le
    _ = ((n:ℝ)+1)⁻¹ := one_div _

theorem normalized_tendsto_zero (L : ι → ℕ → ℝ) (i : ι) :
    Tendsto (fun n => (length L n)⁻¹ * L i n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun n => abs_nonneg _) (normalized_abs_bound L i)
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop_mono (fun n : ℕ => (by linarith : (n:ℝ) ≤ (n:ℝ)+1))
  exact tendsto_natCast_atTop_atTop

theorem exists_lengths (L : ι → ℕ → ℝ) :
    ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
      ∀ i, Tendsto (fun n => (T n)⁻¹ * L i n) atTop (𝓝 0) :=
  ⟨length L,length_positive L,length_tendsto_atTop L,normalized_tendsto_zero L⟩

end
end Maths.SixSpeciesClassification.SegmentLengths
