import Maths.SixSpeciesClassification.BoundaryRepulsion

/-! Long-time growth estimates with a closed constraint on the entire orbit segment. -/
open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction
namespace B1Localization
open Maths.SixSpeciesClassification.TimeAverage
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- All sufficiently long segments staying on a nonnegative marker's zero set
satisfy the strict average bound if every invariant probability there does. -/
theorem long_average (F : ℝ → X → X) (hc : Continuous (Function.uncurry F))
    (add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (marker g : X →ᵇ ℝ) (hn : ∀ x, 0 ≤ marker x) (c : ℝ)
    (mean : ∀ μ : ProbabilityMeasure X, (∀ t ≥ 0, MeasurePreserving (F t) μ μ) →
      (∀ᵐ x ∂(μ : Measure X), marker x = 0) → c < ∫ x, g x ∂(μ : Measure X)) :
    ∀ᶠ T : ℝ in atTop, ∀ x, (∀ t ∈ Icc (0:ℝ) T, marker (F t x) = 0) →
      c*T < ∫ t in (0:ℝ)..T, g (F t x) := by
  classical
  by_contra fail
  rw [eventually_atTop] at fail
  push Not at fail
  choose T hT x keep bad using fun n : ℕ => fail ((n:ℝ)+1)
  have pos (n : ℕ) : 0 < T n := lt_of_lt_of_le (by positivity) (hT n)
  have grows : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ n+1 by linarith).trans (hT n))
      tendsto_natCast_atTop_atTop
  let seq (n : ℕ) := occupation F (T n) (x n)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let μ := (u.map seq).lim
  have cv : Tendsto seq u (𝓝 μ) := (u.map seq).le_nhds_lim
  have test := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp cv
  have path (z : X) : Continuous (fun t => F t z) := hc.comp (continuous_id.prodMk continuous_const)
  have inv := occupation_limit_invariant F path
    (fun _ _ => hc.comp (continuous_const.prodMk continuous_id)) add x T pos
    (grows.mono_left (Ultrafilter.of_le _)) μ cv
  have zero (n : ℕ) : (∫ y, marker y ∂(seq n : Measure X)) = 0 := by
    rw [show seq n = occupation F (T n) (x n) from rfl, occupation_integral F path _ _ (pos n)]
    have eq : (∫ t in (0:ℝ)..T n, marker (F t (x n))) = ∫ _t in (0:ℝ)..T n, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact keep n t (by simpa [uIcc_of_le (pos n).le] using ht)
    simp [eq]
  have mz : (∫ y, marker y ∂(μ : Measure X)) = 0 := by
    apply tendsto_nhds_unique (test marker)
    simpa only [zero] using (tendsto_const_nhds (x := (0:ℝ)) (f := u.toFilter))
  have actual := mean μ inv ((integral_eq_zero_iff_of_nonneg hn (marker.integrable _)).mp mz)
  apply actual.not_ge
  apply le_of_tendsto_of_tendsto' (test g) (tendsto_const_nhds (x := c))
  intro n
  rw [show seq n = occupation F (T n) (x n) from rfl, occupation_integral F path _ _ (pos n)]
  calc _ ≤ (T n)⁻¹ * (c*T n) := mul_le_mul_of_nonneg_left (bad n) (inv_nonneg.mpr (pos n).le)
       _ = c := by field_simp [(pos n).ne']

end B1Localization
