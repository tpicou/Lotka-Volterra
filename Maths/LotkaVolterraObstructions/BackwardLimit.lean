import Maths.LotkaVolterraObstructions.FirstExit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace RelayChain.FirstExit
open Set Filter Topology Metric
noncomputable section

/-- A positive per-capita growth rate in a neighborhood of the source forces
the invading coordinate of a confined past orbit to vanish exponentially there. -/
theorem invader_atBot {u g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (ode : ∀ t ≤ 0, HasDerivAt u (u t * g t) t)
    (hpos : ∀ t ≤ 0, 0 ≤ u t) (rate : ∀ t ≤ 0, c ≤ g t) :
    (∀ t ≤ 0, u t ≤ u 0 * Real.exp (c*t)) ∧ Tendsto u atBot (𝓝 0) := by
  let v := fun t => u t * Real.exp (-c*t)
  have vd (t : ℝ) (ht : t ≤ 0) : HasDerivAt v (u t * Real.exp (-c*t) * (g t-c)) t := by
    convert (ode t ht).mul (((hasDerivAt_id t).const_mul (-c)).exp) using 1
    · rfl
    · simp only [id_eq,mul_one]; ring
  have mono : MonotoneOn v (Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic (0:ℝ)) (fun t ht => (vd t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (vd t (interior_subset (s := Iic 0) ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hu : t ≤ 0 := interior_subset (s := Iic 0) ht
    rw [(vd t hu).deriv]
    exact mul_nonneg (mul_nonneg (hpos t hu) (Real.exp_pos _).le) (sub_nonneg.mpr (rate t hu))
  have bound (t : ℝ) (ht : t ≤ 0) : u t ≤ u 0 * Real.exp (c*t) := by
    have h := mono ht (le_rfl : (0:ℝ) ≤ 0) ht
    simp only [v,mul_zero,Real.exp_zero,neg_mul,Real.exp_neg] at h
    exact (div_le_iff₀ (Real.exp_pos _)).mp (by simpa [div_eq_mul_inv] using h)
  refine ⟨bound,? _⟩
  apply squeeze_zero' ((eventually_le_atBot (0:ℝ)).mono hpos) ((eventually_le_atBot (0:ℝ)).mono bound)
  simpa using (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hc).2 tendsto_id)).const_mul (u 0)

/-- Compactness identifies the past limit once every complete orbit in the
limiting resident face confined to the prescribed compact neighborhood is
constant at the source. -/
theorem past_limit_of_rigidity {X : Type*} [MetricSpace X] {F : ℝ → X → X}
    (hc : Continuous (Function.uncurry F)) {x : ℝ → X}
    (hflow : ∀ t, ∀ s ≥ 0, x (t+s) = F s (x t))
    {K : Set X} (hK : IsCompact K) (past : ∀ t ≤ 0, x t ∈ K)
    {q : X → ℝ} (hq : Continuous q) (vanish : Tendsto (q ∘ x) atBot (𝓝 0))
    {a : X} (rigid : ∀ y : ℝ → X, (∀ t, y t ∈ K) →
      (∀ t, ∀ s ≥ 0, y (t+s) = F s (y t)) → (∀ t, q (y t) = 0) → y 0 = a) :
    Tendsto x atBot (𝓝 a) := by
  by_contra h
  simp only [Metric.tendsto_nhds,eventually_atBot] at h
  push Not at h
  obtain ⟨ε,hε,hbad⟩ := h
  choose T hT hfar using fun n : ℕ => hbad (-(n:ℝ))
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hb : Tendsto T (l : Filter ℕ) atBot :=
    (tendsto_atBot_mono hT (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mono_left (Ultrafilter.of_le _)
  let w := fun (t : ℝ) (n : ℕ) => x (T n+t)
  have shift (t : ℝ) : Tendsto (fun n => T n+t) (l : Filter ℕ) atBot := tendsto_atBot_add_const_right _ t hb
  have lim (t : ℝ) : ∃ z ∈ K, Tendsto (w t) (l : Filter ℕ) (𝓝 z) := by
    have mem : K ∈ ((l.map (w t)):Filter X) := by
      rw [Ultrafilter.coe_map,mem_map]
      filter_upwards [(shift t).eventually_le_atBot 0] with n hn using past _ hn
    exact hK.ultrafilter_le_nhds (l.map (w t)) (le_principal_iff.mpr mem)
  choose y hKy hy using lim
  have relation (t s : ℝ) (hs : 0 ≤ s) : y (t+s) = F s (y t) := by
    have cont : Continuous (F s) := hc.comp (continuous_const.prodMk continuous_id)
    apply tendsto_nhds_unique (hy (t+s))
    apply (cont.continuousAt.tendsto.comp (hy t)).congr
    intro n
    simpa [w,add_assoc] using (hflow (T n+t) s hs).symm
  have qzero (t : ℝ) : q (y t) = 0 :=
    tendsto_nhds_unique (hq.continuousAt.tendsto.comp (hy t)) (vanish.comp (shift t))
  have e := rigid y hKy relation qzero
  have far : ε ≤ dist (y 0) a := le_of_tendsto_of_tendsto'
    tendsto_const_nhds ((hy 0).dist (tendsto_const_nhds (x:=a))) (fun n => by simpa [w] using hfar n)
  simp [e, not_le_of_gt hε] at far

end
end RelayChain.FirstExit

#print axioms RelayChain.FirstExit.invader_atBot
#print axioms RelayChain.FirstExit.past_limit_of_rigidity
