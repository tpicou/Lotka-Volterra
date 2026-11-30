import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Maths.SixSpeciesClassification.Triangular

/-! A fixed-window lower bound along positive population trajectories. -/
namespace Maths.SixSpeciesClassification.SupportRatios
open Set Filter MeasureTheory Topology
noncomputable section

/-- All time offsets can be iterated at once. A fixed-window gain below the
threshold and a uniform lower bound on the derivative give an ultimate
bound throughout the continuous orbit. -/
theorem log_window {L h : ℝ → ℝ} {C M T a : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hM : 0 ≤ M)
    (hd : ∀ t, 0 ≤ t → HasDerivAt L (h t) t) (hc : ContinuousOn h (Ici 0))
    (hl : ∀ t, 0 ≤ t → -M ≤ h t)
    (hwin : ∀ t, 0 ≤ t → L t ≤ C → a ≤ ∫ u in t..t+T, h u) :
    ∀ᶠ t in atTop, C-M*T ≤ L t := by
  have ftc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      ∫ u in s..t, h u = L t-L s := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u hu
      rw [uIcc_of_le hst] at hu
      exact hd _ (hs.trans hu.1)
    · exact ContinuousOn.intervalIntegrable_of_Icc hst (hc.mono (fun _ hu => hs.trans hu.1))
  have drop {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      L s-M*(t-s) ≤ L t := by
    have hint := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hst
      (hc.mono (fun _ hu => hs.trans hu.1))
    have H := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := -M)) hint
      (fun u hu => hl u (hs.trans hu.1))
    rw [ftc hs hst, intervalIntegral.integral_const] at H
    simp only [smul_eq_mul] at H
    nlinarith
  have iter (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
      min (C-M*T) (L s+n*a) ≤ L (s+n*T) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 0 ≤ s+(n:ℝ)*T := by positivity
      have step : s+((n+1:ℕ):ℝ)*T = s+n*T+T := by push_cast; ring
      rw [step, Nat.cast_succ]
      by_cases low : L (s+n*T) ≤ C
      · have H := hwin _ hn low
        rw [ftc hn (by linarith)] at H
        rcases le_total (C-M*T) (L s+n*a) with hy|hy
        · rw [min_eq_left hy] at ih
          exact (min_le_left ..).trans (by linarith)
        · rw [min_eq_right hy] at ih
          exact (min_le_right ..).trans (by nlinarith)
      · have H := drop hn (show s+n*T ≤ s+n*T+T by linarith)
        exact (min_le_left ..).trans (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt ((C-L 0)/a)
  have hNa := (div_lt_iff₀ ha).mp hN
  filter_upwards [eventually_ge_atTop (((N:ℝ)+1)*T)] with t ht
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  let n := ⌊t/T⌋₊
  have hnt : (n:ℝ)*T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht₀ hT.le))
  have htn : t < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  have hnN : (N:ℝ) ≤ n := by
    have h := (lt_of_le_of_lt ht htn)
    exact (by linarith [(lt_of_mul_lt_mul_right h hT.le)] : (N:ℝ) ≤ n)
  let s := t-n*T
  have hs : 0 ≤ s := sub_nonneg.mpr hnt
  have hsT : s ≤ T := by dsimp [s]; nlinarith
  have hstart := drop (show (0:ℝ) ≤ 0 from le_rfl) hs
  have high : C-M*T ≤ L s+(n:ℝ)*a := by
    nlinarith [mul_le_mul_of_nonneg_left hsT hM, mul_le_mul_of_nonneg_right hnN ha.le]
  have hold := iter s hs n
  simpa only [min_eq_left high, s, sub_add_cancel] using hold

/-- The per-capita window test gives an explicit, trajectory-independent
coefficient in the undivided abundance-product inequality. The finite set J
may be empty. -/
theorem abundance_product {ι : Type*} (J : Finset ι) (i : ι) (p : ι → ℝ)
    (x f : ℝ → ι → ℝ) {c M T a : ℝ}
    (hc₀ : 0 < c) (hT : 0 < T) (ha : 0 < a) (hM : 0 ≤ M)
    (hx : ∀ t, 0 ≤ t → ∀ j, 0 < x t j)
    (hd : ∀ t, 0 ≤ t → ∀ j, HasDerivAt (fun s => x s j) (x t j * f t j) t)
    (hc : ContinuousOn (fun t => f t i - ∑ j ∈ J, p j * f t j) (Ici 0))
    (hl : ∀ t, 0 ≤ t → -M ≤ f t i - ∑ j ∈ J, p j * f t j)
    (hwin : ∀ t, 0 ≤ t → x t i ≤ c * ∏ j ∈ J, (x t j)^(p j) →
      a ≤ ∫ u in t..t+T, f u i - ∑ j ∈ J, p j * f u j) :
    ∀ᶠ t in atTop, c * Real.exp (-M*T) * ∏ j ∈ J, (x t j)^(p j) ≤ x t i := by
  classical
  let L := fun t => Real.log (x t i) - ∑ j ∈ J, p j * Real.log (x t j)
  have derivL (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt L (f t i-∑ j ∈ J, p j * f t j) t := by
    have hdlog (j : ι) : HasDerivAt (fun s => Real.log (x s j)) (f t j) t := by
      convert (hd t ht j).log (hx t ht j).ne' using 1
      field_simp [(hx t ht j).ne']
    exact (hdlog i).sub (HasDerivAt.fun_sum (fun j _ => (hdlog j).const_mul (p j)))
  have logProduct (t : ℝ) (ht : 0 ≤ t) :
      Real.log (∏ j ∈ J, (x t j)^(p j)) = ∑ j ∈ J, p j * Real.log (x t j) := by
    rw [Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hx t ht j) _).ne')]
    exact Finset.sum_congr rfl (fun j _ => Real.log_rpow (hx t ht j) _)
  have prodPos (t : ℝ) (ht : 0 ≤ t) : 0 < ∏ j ∈ J, (x t j)^(p j) :=
    Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (hx t ht j) _)
  have win (t : ℝ) (ht : 0 ≤ t) (h : L t ≤ Real.log c) :
      a ≤ ∫ u in t..t+T, f u i - ∑ j ∈ J, p j * f u j := by
    apply hwin t ht
    apply (Real.log_le_log_iff (hx t ht i) (mul_pos hc₀ (prodPos t ht))).mp
    rw [Real.log_mul hc₀.ne' (prodPos t ht).ne', logProduct t ht]
    dsimp [L] at h
    linarith
  filter_upwards [log_window hT ha hM derivL hc hl win,
    eventually_ge_atTop (0:ℝ)] with t h ht
  apply (Real.log_le_log_iff (mul_pos (mul_pos hc₀ (Real.exp_pos _)) (prodPos t ht))
    (hx t ht i)).mp
  rw [Real.log_mul (mul_pos hc₀ (Real.exp_pos _)).ne' (prodPos t ht).ne',
    Real.log_mul hc₀.ne' (Real.exp_pos _).ne', Real.log_exp, logProduct t ht]
  dsimp [L] at h
  linarith

/-- A limit of points satisfying the undivided comparison cannot have the
entire donor set present while the protected species is absent. -/
theorem support_at_limit {ι β : Type*} {l : Filter β} [l.NeBot]
    (J : Finset ι) (i : ι) (p : ι → ℝ) (x : β → ι → ℝ) (y : ι → ℝ) {b : ℝ}
    (hb : 0 < b) (ht : ∀ j, Tendsto (fun t => x t j) l (𝓝 (y j)))
    (hbound : ∀ᶠ t in l, b * ∏ j ∈ J, (x t j)^(p j) ≤ x t i)
    (hy : ∀ j ∈ J, 0 < y j) : 0 < y i := by
  have prodLimit : Tendsto (fun t => ∏ j ∈ J, (x t j)^(p j)) l (𝓝 (∏ j ∈ J, (y j)^(p j))) :=
    tendsto_finsetProd J (fun j hj =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (hy j hj).ne')).tendsto.comp (ht j))
  have lower := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul prodLimit) (ht i) hbound
  exact (mul_pos hb (Finset.prod_pos (fun j hj => Real.rpow_pos_of_pos (hy j hj) _))).trans_le lower

end
end Maths.SixSpeciesClassification.SupportRatios
