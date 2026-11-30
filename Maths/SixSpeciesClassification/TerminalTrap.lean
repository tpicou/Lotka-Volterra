import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Extending a strict boundary return and a continuous growth multiplier
to a trapping neighborhood of interior points. -/
namespace Maths.SixSpeciesClassification.TerminalTrap
open Set Filter Function Topology

/-- A compact set whose zero level is contained in an open set has a whole
small sublevel inside that open set. -/
theorem compact_sublevel {X : Type*} [TopologicalSpace X] {N U : Set X}
    (hN : IsCompact N) (hU : IsOpen U) {V : X → ℝ} (hV : Continuous V)
    (hn : ∀ x ∈ N, 0 ≤ V x) (hzero : ∀ x ∈ N, V x = 0 → x ∈ U) :
    ∃ δ > (0 : ℝ), ∀ x ∈ N, V x ≤ δ → x ∈ U := by
  obtain ⟨a, ha, bound⟩ := (hN.diff hU).exists_forall_le' hV.continuousOn
    (a := (0 : ℝ)) (fun x hx => lt_of_le_of_ne (hn x hx.1)
      (fun h => hx.2 (hzero x hx.1 h.symm)))
  refine ⟨a/2, half_pos ha, fun x hx small => ?_⟩
  by_contra outside
  have := bound x ⟨hx, outside⟩
  linarith

/-- A time-step map sending the boundary portion of a compact neighborhood
strictly inside and multiplying by a factor below q there traps a small
sublevel. Its iterates decay geometrically at every start in that sublevel. -/
theorem compact_return {X : Type*} [TopologicalSpace X] {N : Set X}
    (hN : IsCompact N) {F : X → X} (hF : Continuous F)
    {V g : X → ℝ} (hV : Continuous V) (hg : Continuous g)
    (hVn : ∀ x, 0 ≤ V x) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hmap : ∀ x ∈ N, V (F x) = g x * V x)
    (hbd : ∀ x ∈ N, V x = 0 → F x ∈ interior N ∧ g x < q) :
    ∃ δ > (0 : ℝ), ∀ x ∈ N, V x ≤ δ → ∀ n : ℕ,
      F^[n] x ∈ N ∧ V (F^[n] x) ≤ q^n * V x := by
  let U := F ⁻¹' interior N ∩ g ⁻¹' Iio q
  have hU : IsOpen U := (isOpen_interior.preimage hF).inter (isOpen_Iio.preimage hg)
  obtain ⟨δ, hd, hδ⟩ := compact_sublevel hN hU hV (fun x _ => hVn x) hbd
  refine ⟨δ, hd, fun x hx small n => ?_⟩
  induction n with
  | zero => simpa
  | succ n ih =>
    have bound : V (F^[n] x) ≤ δ :=
      ih.2.trans ((mul_le_of_le_one_left (hVn x) (pow_le_one₀ hq hq1.le)).trans small)
    have good := hδ _ ih.1 bound
    change F (F^[n] x) ∈ interior N ∧ g (F^[n] x) < q at good
    rw [iterate_succ_apply']
    refine ⟨interior_subset good.1, ?_⟩
    rw [hmap _ ih.1, pow_succ]
    calc
      _ ≤ q * V (F^[n] x) := mul_le_mul_of_nonneg_right good.2.le (hVn _)
      _ ≤ q * (q^n * V x) := mul_le_mul_of_nonneg_left ih.2 hq
      _ = _ := by ring

/-- A bounded change between consecutive returns gives convergence for all
real times, with the trapping estimate supplied only at the sampled times. -/
theorem continuous_decay {v : ℝ → ℝ} {q C T : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C) (hT : 0 < T)
    (hv : ∀ t, 0 ≤ t → 0 ≤ v t) (steps : ∀ n : ℕ, v (n*T) ≤ q^n * v 0)
    (segments : ∀ n : ℕ, ∀ s ∈ Icc 0 T, v (n*T+s) ≤ C * v (n*T)) :
    Tendsto v atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => C * (q^n * v 0)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (v 0))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually_lt_const he)
  refine eventually_atTop.mpr ⟨(N:ℝ)*T, fun t ht => ?_⟩
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  let n := ⌊t / T⌋₊
  have hNn : N ≤ n := Nat.le_floor ((le_div_iff₀ hT).mpr ht)
  have hstart : (n:ℝ)*T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht₀ hT.le))
  have hfinish : t < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  have hoff : t - n*T ∈ Icc 0 T := ⟨sub_nonneg.mpr hstart, by nlinarith⟩
  have bound := segments n (t - n*T) hoff
  rw [add_sub_cancel] at bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv t ht₀)]
  exact bound.trans_lt ((mul_le_mul_of_nonneg_left (steps n) hC).trans_lt (hN n hNn))

/-- For the natural powers in the B1 certificate, vanishing of the product
forces some abundance below any prescribed positive threshold at every
sufficiently late time. The species can change with time. -/
theorem approaching_boundary {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (x : ℝ → ι → ℝ) (vanishes : Tendsto (fun t => ∏ i, x t i ^ q i) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∃ i, x t i < ε := by
  intro ε he
  have positive : 0 < ∏ i, ε ^ q i :=
    Finset.prod_pos (fun i _ => pow_pos he (q i))
  filter_upwards [vanishes.eventually_lt_const positive] with t ht
  by_contra! outside
  exact ht.not_ge (Finset.prod_le_prod₀ (fun i _ => pow_nonneg he.le (q i))
    (fun i _ => pow_le_pow_left₀ he.le (outside i) (q i)))

theorem coordinate_evolution (x h : ℝ → ℝ) (hc : Continuous x) (hh : Continuous h)
    {T : ℝ} (hT : 0 ≤ T) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt x (x t * h t) t) :
    x T = x 0 * Real.exp (∫ s in (0:ℝ)..T, h s) := by
  let I := fun t => ∫ s in (0:ℝ)..t, h s
  have hI (t : ℝ) : HasDerivAt I (h t) t := (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hcont : Continuous I := continuous_iff_continuousAt.mpr (fun t => (hI t).continuousAt)
  have zero (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => x s * Real.exp (-I s)) 0 t := by
    convert (hd t ht).mul (hI t).neg.exp using 1
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (f := fun s => x s * Real.exp (-I s)) (hc.mul (Real.continuous_exp.comp hcont.neg)).continuousOn zero
    (intervalIntegrable_const (c := (0 : ℝ)))
  have atZero : I 0 = 0 := by simp [I]
  simp only [atZero, neg_zero, Real.exp_zero, mul_one, intervalIntegral.integral_zero] at eq
  have he : x T * Real.exp (-I T) = x 0 := by linarith
  change x T = x 0 * Real.exp (I T)
  rw [← he, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The population equations give the exact monomial return multiplier on every
face, including initial states with zero abundance. -/
theorem monomial_evolution {ι : Type*} [Fintype ι] (q : ι → ℕ) (x h : ι → ℝ → ℝ)
    (hx : ∀ i, Continuous (x i)) (hh : ∀ i, Continuous (h i)) {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivAt (x i) (x i t * h i t) t) :
    (∏ i, (x i T)^q i) = (∏ i, (x i 0)^q i) *
      Real.exp (∫ t in (0:ℝ)..T, ∑ i, (q i : ℝ) * h i t) := by
  have integrable (i : ι) : IntervalIntegrable (fun t => (q i : ℝ) * h i t)
      MeasureTheory.volume 0 T := (continuous_const.mul (hh i)).intervalIntegrable ..
  rw [intervalIntegral.integral_finsetSum (fun i _ => integrable i), Real.exp_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [coordinate_evolution (x i) (h i) (hx i) (hh i) hT (hode i), mul_pow,
    intervalIntegral.integral_const_mul, Real.exp_nat_mul]

end Maths.SixSpeciesClassification.TerminalTrap
