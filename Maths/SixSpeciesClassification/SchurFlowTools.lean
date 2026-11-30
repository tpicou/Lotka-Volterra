import Maths.Counterexample.GlobalFlow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact

/-! Auxiliary existence and first-contact results for strict invariant regions. -/
namespace Maths.SixSpeciesClassification.SchurFlowTools
open Set Filter Metric Topology
open scoped NNReal
noncomputable section

abbrev State := Fin 6 → ℝ

/-- Solve a bounded globally Lipschitz vector field on the entire forward
half-line by uniqueness on overlapping Picard intervals. -/
theorem bounded_forward (F : State → State) (K L : ℝ≥0) (hf : LipschitzWith K F)
    (hL : ∀ x, ‖F x‖ ≤ L) (z : State) :
    ∃ y : ℝ → State, y 0 = z ∧ ∀ t, 0 ≤ t → HasDerivAt y (F (y t)) t := by
  have solve (T : ℝ) (hT : 0 < T) :
      ∃ y : ℝ → State, y 0 = z ∧ ∀ t ∈ Ioo (-1) T, HasDerivAt y (F (y t)) t := by
    let t₀ : Icc (-1:ℝ) T := ⟨0, by constructor <;> linarith⟩
    have hp : IsPicardLindelof (fun _ => F) t₀ z (L * Real.toNNReal (max T 1)) 0 L K := by
      constructor
      · exact fun _ _ => hf.lipschitzOnWith
      · exact fun _ _ => continuousOn_const
      · exact fun _ _ x _ => hL x
      · simp [t₀, Real.toNNReal_of_nonneg (le_trans zero_le_one (le_max_right T 1))]
    obtain ⟨y, hy, hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨y, hy, fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  let T := fun t : ℝ => |t|+1
  have hT (t) : 0 < T t := by dsimp [T]; positivity
  choose y hy hd using (fun t => solve (T t) (hT t))
  let x := fun s => y s s
  have glue (s t : ℝ) (hs : s ∈ Ioo (-1) (T t)) : x s = y t s := by
    have h₀ : (0:ℝ) ∈ Ioo (-1) (min (T s) (T t)) := ⟨by norm_num, lt_min (hT s) (hT t)⟩
    have hst : s < T s := by dsimp [T]; linarith [le_abs_self s]
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => Set.univ)
      (fun _ _ => hf.lipschitzOnWith) h₀
      (fun u hu => ⟨hd s u ⟨hu.1, hu.2.trans_le (min_le_left ..)⟩, trivial⟩)
      (fun u hu => ⟨hd t u ⟨hu.1, hu.2.trans_le (min_le_right ..)⟩, trivial⟩)
      ((hy s).trans (hy t).symm) ⟨hs.1, lt_min hst hs.2⟩
  refine ⟨x, hy 0, fun t ht => ?_⟩
  have h : t ∈ Ioo (-1) (T t) := ⟨by linarith, by dsimp [T]; linarith [le_abs_self t]⟩
  apply (hd t t h).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs using glue s t hs

def cap (v : State) : State := fun i => Real.exp (min (v i) (Real.log 200))

private theorem cap_lipschitz : LipschitzWith 200 cap := by
  have expLip : LipschitzOnWith 200 Real.exp (Iic (Real.log 200)) := by
    apply (convex_Iic _).lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => Real.differentiableAt_exp)
    intro x hx
    change ‖deriv Real.exp x‖ ≤ (200 : ℝ)
    simpa [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] using
      (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log (by norm_num : 0 < (200:ℝ)))
  apply LipschitzWith.of_dist_le_mul
  intro v w
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro i
  apply (expLip.dist_le_mul _ (show min (v i) (Real.log 200) ≤ _ from min_le_right ..)
    _ (show min (w i) (Real.log 200) ≤ _ from min_le_right ..)).trans
  gcongr
  have hm := (LipschitzWith.id.const_min (Real.log 200)).dist_le_mul (v i) (w i)
  exact (by simpa [min_comm] using hm : dist (min (v i) (Real.log 200)) (min (w i) (Real.log 200))
    ≤ dist (v i) (w i)).trans (dist_le_pi_dist v w i)

/-- Every smooth per-capita vector field has positive global trajectories
after capping the density inputs to those rates at 200. -/
theorem capped_positive_flow (g : State → State) (hg : ContDiff ℝ 1 g)
    (z : State) (hz : ∀ i, 0 < z i) :
    ∃ x : ℝ → State, x 0 = z ∧ (∀ t i, 0 < x t i) ∧ ∀ t, 0 ≤ t → ∀ i,
      HasDerivAt (fun s => x s i) (x t i * g (fun j => min (x t j) 200) i) t := by
  let U : State := fun _ => 200
  have hbox (v : State) : cap v ∈ Icc 0 U := by
    refine ⟨fun i => (Real.exp_pos _).le, fun i => ?_⟩
    exact (Real.exp_le_exp.mpr (min_le_right ..)).trans_eq (Real.exp_log (by norm_num))
  obtain ⟨K, hK⟩ := hg.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Icc (0:State) U) isCompact_Icc
  have hLip : LipschitzWith (K*200) (fun v => g (cap v)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hK.dist_le_mul _ (hbox x) _ (hbox y)).trans (by
      rw [NNReal.coe_mul, mul_assoc]; gcongr; exact cap_lipschitz.dist_le_mul x y)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:State) U)
    hg.continuous.continuousOn
  obtain ⟨v, hv, hd⟩ := bounded_forward _ _ (Real.toNNReal M) hLip
    (fun v => (hM _ (hbox v)).trans (Real.le_coe_toNNReal _)) (fun i => Real.log (z i))
  refine ⟨fun t i => Real.exp (v t i), ?_, fun _ _ => Real.exp_pos _, ?_⟩
  · funext i
    simp [hv, Real.exp_log (hz i)]
  · intro t ht i
    have h := ((ContinuousLinearMap.proj i : State →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hd t ht)).exp
    have heq : cap (v t) = fun j => min (Real.exp (v t j)) 200 := by
      funext j
      simp [cap, Monotone.map_min Real.exp_monotone, Real.exp_log (by norm_num : 0 < (200:ℝ))]
    simpa [heq] using h

/-- A finite family of strict scalar inequalities stays strict if at every
first possible contact all active inequalities point strictly inward. -/
theorem strict_barriers {ι : Type*} [Fintype ι] (b : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (b i) (Ici 0)) (h₀ : ∀ i, b i 0 < 0)
    (hin : ∀ t, 0 < t → (∀ i, b i t ≤ 0) → ∀ i, b i t = 0 →
      ∃ d < 0, HasDerivAt (b i) d t) :
    ∀ t, 0 ≤ t → ∀ i, b i t < 0 := by
  classical
  intro T hT i
  by_contra! hbad
  let bad := {t : ℝ | t ∈ Icc 0 T ∧ ∃ j, 0 ≤ b j t}
  have hcomp : IsCompact bad := by
    have heq : bad = ⋃ j, {t ∈ Icc 0 T | 0 ≤ b j t} := by ext t; simp [bad, and_comm]
    rw [heq]
    apply isCompact_iUnion
    intro j
    exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const ((hc j).mono fun t ht => ht.1)) (fun _ h => h.1)
  obtain ⟨t, ht, hmin⟩ := hcomp.exists_isLeast ⟨T, ⟨⟨hT, le_rfl⟩, i, hbad⟩⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (by
    intro e
    obtain ⟨j, hj⟩ := ht.2
    exact (h₀ j).not_ge (e ▸ hj))
  have before {s : ℝ} (hs : s ∈ Ico 0 t) (j : ι) : b j s < 0 := by
    by_contra! hb
    exact hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, j, hb⟩)
  have left : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t := by
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Iio t)) (lt_mem_nhds ht0)]
      with s hs hp
    exact ⟨hp.le, hs⟩
  have hle (j) : b j t ≤ 0 := by
    have hh := (hc j t ht0.le).tendsto.mono_left (by
      exact nhdsWithin_le_of_mem ((left.mono fun s hs => hs.1) : Ici 0 ∈ 𝓝[<] t))
    exact le_of_tendsto hh (left.mono fun s hs => (before hs j).le)
  obtain ⟨j, hj⟩ := ht.2
  have hz := le_antisymm (hle j) hj
  obtain ⟨d, hd, hder⟩ := hin t ht0 hle j hz
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun s hs => ne_of_lt hs))
  have hnn : 0 ≤ d := le_of_tendsto_of_tendsto tendsto_const_nhds hslope (by
    filter_upwards [left] with s hs
    rw [slope_def_field, hz]
    exact div_nonneg_iff.mpr (Or.inr ⟨by simpa using (before hs j).le, sub_nonpos.mpr hs.2.le⟩))
  exact hd.not_ge hnn

end
end Maths.SixSpeciesClassification.SchurFlowTools
