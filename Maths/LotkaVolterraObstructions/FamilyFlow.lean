import Maths.LotkaVolterraObstructions.Family
import Maths.LotkaVolterraObstructions.BoxFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Global forward trajectories of the concrete unit-speed relay family. The box
bounds are explicit functions of the initial state and of the relay index. -/

namespace RelayChain.Family
open Set Filter MeasureTheory Topology
noncomputable section

abbrev Solution {m : ℕ} (x : ℝ → State m) := BoxFlow.ForwardSolution field x

private theorem smooth_entry (m : ℕ) (j : Fin (m+1)) :
    ContDiff ℝ 1 (fun x : State m => entry x j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [entry]
    fun_prop
  · simp [entry]
    fun_prop

theorem smooth_rate (m : ℕ) (j : Species m) : ContDiff ℝ 1 (fun x : State m => rate x j) := by
  cases j with
  | inl i =>
    have he := smooth_entry m (Fin.last m)
    fin_cases i <;> simp [rate, coreRates] <;> fun_prop
  | inr i =>
    have he := smooth_entry m i.castSucc
    simp only [rate]
    fun_prop

theorem smooth_field (m : ℕ) : ContDiff ℝ 1 (@field m) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ ℝ i).mul (smooth_rate m i)

def boxCore (B : ℝ) : Core := ![21*B,16*B,B,B,200*B]
def upper (m : ℕ) (B : ℝ) : State m := lift m (boxCore B)

theorem upper_ge {B : ℝ} (hB : 3 ≤ B) (m : ℕ) (j : Species m) : B ≤ upper m B j := by
  cases j with
  | inl i => fin_cases i <;> norm_num [upper, lift, boxCore] <;> linarith
  | inr i =>
    have := Nat.cast_nonneg (α := ℝ) i.val
    norm_num [upper, lift, boxCore]
    linarith

private theorem entry_mono {m : ℕ} {x y : State m} (h : x ≤ y) (j : Fin (m+1)) :
    entry x j ≤ entry y j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [entry] using mul_le_mul_of_nonneg_left (h (.inl 1)) (by norm_num : (0:ℝ) ≤ 12)
  · simpa [entry] using h (.inr i)

theorem upper_inward {B : ℝ} (hB : 3 ≤ B) {m : ℕ} (x : State m)
    (hx : x ∈ Icc 0 (upper m B)) (j : Species m) (top : x j = upper m B j) :
    field x j ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (hx.1 j)
  cases j with
  | inr i =>
    have bound := entry_mono hx.2 i.castSucc
    simp only [upper, entry_lift, Fin.val_castSucc] at bound
    simp [rate, top, upper, lift]
    linarith
  | inl i =>
    have b₂ := hx.2 (.inl 1)
    have b₃ := hx.2 (.inl 2)
    have b₄ := hx.2 (.inl 3)
    have n₁ : 0 ≤ x (.inl 0) := hx.1 _
    have n₅ : 0 ≤ x (.inl 4) := hx.1 _
    have bz := entry_mono hx.2 (Fin.last m)
    simp [upper, entry_lift, lift, boxCore] at b₂ b₃ b₄ bz
    fin_cases i <;> simp [upper, lift, boxCore] at top <;>
      simp [rate, coreRates] <;> linarith

/-- An actual positive coordinate keeps its sign at every finite time, and a
coordinate initially zero stays on its extinction face. -/
theorem support {m : ℕ} {x : ℝ → State m} (hx : Solution x) (i : Species m)
    {t : ℝ} (ht : 0 ≤ t) :
    (x t i = 0 ↔ x 0 i = 0) ∧ (0 < x t i ↔ 0 < x 0 i) := by
  let g := fun s : ℝ => rate (x (max 0 s)) i
  have hc : Continuous (fun s : ℝ => x (max 0 s)) :=
    (show ContinuousOn x (Ici 0) from fun s hs => (hx s hs).continuousAt.continuousWithinAt).comp_continuous
      (continuous_const.max continuous_id) (fun s => le_max_left 0 s)
  have hg : Continuous g := (smooth_rate m i).continuous.comp hc
  let v := fun s : ℝ => Real.exp (-(∫ u in (0 : ℝ)..s, g u))
  have hv (s : ℝ) : HasDerivAt v (-g s * v s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    simpa [v, mul_comm] using hi.neg.exp
  have hp (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun u => x u i * v u) 0 s := by
    convert ((hasDerivAt_pi.mp (hx s hs) i).mul (hv s)) using 1
    simp [field, g, max_eq_right hs]
    ring
  have heq := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := fun u => x u i * v u)
    (fun s hs => (hp s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hp s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hf : x t i * v t = x 0 i := by simpa [v] using heq
  have hvp : 0 < v t := Real.exp_pos _
  rw [← hf]
  simp [hvp.ne', mul_pos_iff_of_pos_right hvp]

theorem first_lower {m : ℕ} {x : ℝ → State m} (hx : Solution x)
    (hpos : ∀ t ≥ 0, 0 ≤ x t) {t : ℝ} (ht : 0 ≤ t) :
    min 1 (x 0 (.inl 0)) ≤ x t (.inl 0) := by
  let c := min 1 (x 0 (.inl 0))
  have h := BoxFlow.scalar_barrier (u := fun t => -x t (.inl 0)) (c := -c)
    (fun s hs => (hasDerivAt_pi.mp (hx s hs) (.inl 0)).neg)
    (neg_le_neg (min_le_right ..)) (by
      intro s hs hlo
      apply neg_nonpos.mpr
      apply mul_nonneg (hpos s hs (.inl 0))
      have h₁ : x s (.inl 0) ≤ c := neg_le_neg_iff.mp hlo
      have h₂ : 0 ≤ x s (.inl 1) := hpos s hs _
      have h₃ : 0 ≤ x s (.inl 2) := hpos s hs _
      have hc : c ≤ 1 := min_le_left ..
      norm_num [rate, coreRates]
      linarith) t ht
  exact neg_le_neg_iff.mp h

/-- Every nonnegative initial value admits a global solution in an explicit
bounded box. All classical solutions from that value agree in forward time. -/
theorem global_solution {m : ℕ} (z : State m) (hz : 0 ≤ z) :
    ∃ x : ℝ → State m, x 0 = z ∧ Solution x ∧
      (∀ t ≥ 0, x t ∈ Icc 0 (upper m (max 3 ‖z‖))) ∧
      ∀ y : ℝ → State m, y 0 = z → Solution y → ∀ t ≥ 0, y t = x t := by
  let B := max 3 ‖z‖
  have hB : 3 ≤ B := le_max_left ..
  have hb (i : Species m) : z i ≤ upper m B i :=
    (le_abs_self _).trans ((norm_le_pi_norm z i).trans ((le_max_right ..).trans (upper_ge hB m i)))
  have hU : 0 ≤ upper m B := fun i => (by linarith : 0 ≤ B).trans (upper_ge hB m i)
  obtain ⟨flow, _, hflow, _⟩ := BoxFlow.box_solutions field (smooth_field m) (upper m B) hU
    (fun y _ i hi => by simp [field, hi]) (upper_inward hB)
  obtain ⟨hzero, hsol, hbox⟩ := hflow z ⟨hz,hb⟩
  exact ⟨flow z,hzero,hsol,hbox,fun y hy hys t ht =>
    BoxFlow.forward_unique field (smooth_field m) hys hsol (hy.trans hzero.symm) ht⟩

end
end RelayChain.Family

#print axioms RelayChain.Family.global_solution
#print axioms RelayChain.Family.support
