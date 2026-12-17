import Maths.SixSpeciesClassification.InvariantAverage
import Maths.SixSpeciesClassification.TerminalTrap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A compact repeller gives uniform persistence of a boundary-defining
function. The invariant-mean criterion in this file requires ONE observable
positive against every boundary invariant probability; local Morse-component
weights are a separate argument. No specific sign pattern is certified here. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.BoundaryRepulsion
noncomputable section

/-- Expansion below a threshold and a positive global one-step multiplier
force a uniform eventual lower bound. The entry time may depend on the
positive initial value. -/
theorem sequence_persistence (v : ℕ → ℝ) {d q m : ℝ}
    (hd : 0 < d) (hq : 1 < q) (hm : 0 < m) (hm1 : m ≤ 1)
    (hstart : 0 < v 0)
    (step : ∀ n, m * v n ≤ v (n+1))
    (expand : ∀ n, v n ≤ d → q * v n ≤ v (n+1)) :
    ∃ N : ℕ, ∀ n ≥ N, m*d ≤ v n := by
  have escapes : ∃ N : ℕ, d ≤ v N := by
    by_contra! hsmall
    have geometric : ∀ n : ℕ, q^n * v 0 ≤ v n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          q^(n+1) * v 0 = q * (q^n * v 0) := by ring
          _ ≤ q * v n := mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ v (n+1) := expand n (hsmall n).le
    have grows : Tendsto (fun n : ℕ => q^n * v 0) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const hstart
    obtain ⟨n, hn⟩ := (grows.eventually_gt_atTop d).exists
    exact (hsmall n).not_ge (hn.le.trans (geometric n))
  obtain ⟨N, hN⟩ := escapes
  refine ⟨N, ?_⟩
  have base : m*d ≤ v N := (mul_le_of_le_one_left hd.le hm1).trans hN
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    by_cases small : v n ≤ d
    · have hv : 0 ≤ v n := (mul_pos hm hd).le.trans ih
      exact ih.trans ((le_mul_of_one_le_left hv hq.le).trans (expand n small))
    · exact (mul_le_mul_of_nonneg_left (le_of_not_ge small) hm.le).trans (step n)

/-- A positive continuous return multiplier that is strictly bigger than
one on the zero set makes that zero set a uniform repeller for the return
map. The compact phase space and map into itself encode forward confinement. -/
theorem compact_map_persistence {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → X) (V g : X → ℝ) (hV : Continuous V) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ V x) (hgp : ∀ x, 0 < g x)
    (evolve : ∀ x, V (F x) = g x * V x)
    (boundary : ∀ x, V x = 0 → 1 < g x) :
    ∃ η > (0:ℝ), ∀ x, 0 < V x → ∃ N : ℕ, ∀ n ≥ N, η ≤ V (F^[n] x) := by
  have compactZero : IsCompact {x | V x = 0} :=
    (isClosed_eq hV continuous_const).isCompact
  obtain ⟨a, ha, hbound⟩ := compactZero.exists_forall_le' hg.continuousOn
    (a := (1:ℝ)) (fun x hx => boundary x hx)
  let q := (a+1)/2
  have hq : 1 < q := by dsimp [q]; linarith
  have hqbd : ∀ x, V x = 0 → q < g x := by
    intro x hx
    have := hbound x hx
    dsimp [q]
    linarith
  obtain ⟨d, hd, hnear⟩ := TerminalTrap.compact_sublevel isCompact_univ
    (isOpen_lt continuous_const hg) hV (fun x _ => hn x)
    (fun x _ hx => hqbd x hx)
  obtain ⟨b, hb, hlow⟩ := isCompact_univ.exists_forall_le' hg.continuousOn
    (a := (0:ℝ)) (fun x _ => hgp x)
  let m := min b 1
  have hm : 0 < m := lt_min hb zero_lt_one
  have hm1 : m ≤ 1 := min_le_right _ _
  refine ⟨m*d, mul_pos hm hd, fun x hx => ?_⟩
  apply sequence_persistence (fun n => V (F^[n] x)) hd hq hm hm1
  · simpa using hx
  · intro n
    rw [iterate_succ_apply', evolve]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hlow _ (mem_univ _))) (hn _)
  · intro n hs
    rw [iterate_succ_apply', evolve]
    exact mul_le_mul_of_nonneg_right (hnear _ (mem_univ _) hs).le (hn _)

/-- Uniform persistence at sampled times extends to all late real times
when each intervening segment loses at most a common positive factor. -/
theorem continuous_persistence (v : ℝ → ℝ) {η c T : ℝ}
    (_hη : 0 < η) (hc : 0 < c) (hT : 0 < T)
    (steps : ∃ N : ℕ, ∀ n ≥ N, η ≤ v ((n:ℝ)*T))
    (segments : ∀ n : ℕ, ∀ s ∈ Icc 0 T, c*v ((n:ℝ)*T) ≤ v ((n:ℝ)*T+s)) :
    ∀ᶠ t : ℝ in atTop, c*η ≤ v t := by
  obtain ⟨N,hN⟩ := steps
  refine eventually_atTop.mpr ⟨(N:ℝ)*T, fun t ht => ?_⟩
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  let n := ⌊t/T⌋₊
  have hNn : N ≤ n := Nat.le_floor ((le_div_iff₀ hT).mpr ht)
  have hstart : (n:ℝ)*T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht₀ hT.le))
  have hfinish : t < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  have hoff : t-(n:ℝ)*T ∈ Icc 0 T := ⟨sub_nonneg.mpr hstart, by nlinarith⟩
  have hs := segments n (t-(n:ℝ)*T) hoff
  rw [add_sub_cancel] at hs
  exact (mul_le_mul_of_nonneg_left (hN n hNn) hc.le).trans hs

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A finite orbit integral varies continuously with its initial state. -/
theorem continuous_orbit_integral (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (g : X → ℝ) (hg : Continuous g)
    {T : ℝ} (hT : 0 ≤ T) : Continuous (fun x => ∫ t in (0:ℝ)..T, g (F t x)) := by
  have h : Continuous (Function.uncurry (fun x t => g (F t x))) :=
    hg.comp (hF.comp continuous_swap)
  have hc := continuous_parametric_integral_of_continuous (μ := volume) h (isCompact_Icc (a := (0:ℝ)) (b := T))
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT] using hc

omit [CompactSpace X] in
/-- A bounded per-capita growth law bounds every short loss uniformly. -/
theorem orbit_integral_lower (F : ℝ → X → X)
    (hpath : ∀ x, Continuous fun t => F t x) (g : X →ᵇ ℝ)
    (x : X) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    -‖g‖*T ≤ ∫ t in (0:ℝ)..s, g (F t x) := by
  have hbound : ∀ t : ℝ, -‖g‖ ≤ g (F t x) := by
    intro t
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (F t x))).1
  have hi := intervalIntegral.integral_mono (μ := volume) hs
    (intervalIntegrable_const (c := -‖g‖))
    ((g.continuous.comp (hpath x)).intervalIntegrable 0 s) hbound
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hmul := mul_le_mul_of_nonpos_left hsT (neg_nonpos.mpr (norm_nonneg g))
  exact hmul.trans (by simpa only [Function.comp_def, mul_comm] using hi)

/-- A positive growth integral on the entire zero boundary gives a uniform
eventual positive value of V along all positive orbits in the compact flow.
The exact multiplier, rather than its conclusion, is the dynamical input. -/
theorem flow_persistence_of_boundary_block (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (V : X → ℝ) (hV : Continuous V) (hn : ∀ x, 0 ≤ V x) (g : X →ᵇ ℝ)
    (evolve : ∀ t ≥ 0, ∀ x, V (F t x) = V x * Real.exp (∫ s in (0:ℝ)..t, g (F s x)))
    {T : ℝ} (hT : 0 < T)
    (boundary : ∀ x, V x = 0 → 0 < ∫ t in (0:ℝ)..T, g (F t x)) :
    ∃ δ > (0:ℝ), ∀ x, 0 < V x → ∀ᶠ t : ℝ in atTop, δ ≤ V (F t x) := by
  have path (x : X) : Continuous fun t => F t x := hF.comp (continuous_id.prodMk continuous_const)
  let mult := fun x => Real.exp (∫ t in (0:ℝ)..T, g (F t x))
  have hm : Continuous mult := Real.continuous_exp.comp (continuous_orbit_integral F hF g g.continuous hT.le)
  obtain ⟨η,hη,hηbound⟩ := compact_map_persistence (F T) V mult hV hm hn
    (fun _ => Real.exp_pos _) (fun x => by simpa [mult, mul_comm] using evolve T hT.le x)
    (fun x hx => Real.one_lt_exp_iff.mpr (boundary x hx))
  let c := Real.exp (-‖g‖*T)
  have hc : 0 < c := Real.exp_pos _
  refine ⟨c*η, mul_pos hc hη, fun x hx => ?_⟩
  have iteration : ∀ n : ℕ, (F T)^[n] x = F ((n:ℝ)*T) x := by
    intro n
    induction n with
    | zero => simpa using (h0 x).symm
    | succ n ih =>
      rw [iterate_succ_apply', ih, hadd T hT.le _ (by positivity), Nat.cast_add, Nat.cast_one]
      congr 1
      ring
  apply continuous_persistence (fun t => V (F t x)) hη hc hT
  · obtain ⟨N,hN⟩ := hηbound x hx
    exact ⟨N, fun n hn => by simpa [iteration n] using hN n hn⟩
  · intro n s hs
    rw [← hadd s hs.1 _ (by positivity), evolve s hs.1]
    have hl : c ≤ Real.exp (∫ t in (0:ℝ)..s, g (F t (F ((n:ℝ)*T) x))) :=
      Real.exp_le_exp.mpr (orbit_integral_lower F path g _ hs.1 hs.2)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hl (hn _)

/-- Positive invariant means give a common finite orbit block with a
prescribed positive gain, including when the compact state space is a
closed boundary subtype. -/
theorem exists_positive_block [MeasurableSpace X] [BorelSpace X]
    (F : ℝ → X → X) (hpath : ∀ x, Continuous fun t => F t x)
    (hspace : ∀ t ≥ 0, Continuous (F t))
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (g : X →ᵇ ℝ) (gain : ℝ)
    (hmean : ∀ μ : ProbabilityMeasure X, (∀ t ≥ 0, MeasurePreserving (F t) μ μ) →
      0 < ∫ x, g x ∂(μ : Measure X)) :
    ∃ T > (0:ℝ), ∀ x, gain < ∫ t in (0:ℝ)..T, g (F t x) := by
  obtain ⟨T,hT,h⟩ := TimeAverage.exists_negative_block F hpath hspace hadd (-g) (-gain) (by
    intro μ hi
    simpa only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg, neg_lt_zero]
      using hmean μ hi)
  refine ⟨T,hT,fun x => ?_⟩
  have hx := h x
  simpa only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, intervalIntegral.integral_neg,
    neg_lt_neg_iff] using hx

omit [CompactSpace X] in
/-- A multiplicative evolution preserves its zero set at every forward time. -/
theorem zero_preserved (F : ℝ → X → X) (V : X → ℝ) (g : X →ᵇ ℝ)
    (evolve : ∀ t ≥ 0, ∀ x, V (F t x) = V x * Real.exp (∫ s in (0:ℝ)..t, g (F s x))) :
    ∀ t ≥ 0, ∀ x, V x = 0 → V (F t x) = 0 := by
  intro t ht x hx
  rw [evolve t ht, hx, zero_mul]

/-- Restrict the nonnegative-time evolution to the zero boundary. The
extension to negative times is clamped at zero, as in the occupation theorem. -/
def zeroFlow (F : ℝ → X → X) (V : X → ℝ)
    (keep : ∀ t ≥ 0, ∀ x, V x = 0 → V (F t x) = 0) :
    ℝ → {x // V x = 0} → {x // V x = 0} :=
  fun t x => ⟨F (max t 0) x.val, keep _ (le_max_right _ _) _ x.property⟩

omit [CompactSpace X] in
theorem zeroFlow_continuous (F : ℝ → X → X) (V : X → ℝ)
    (keep : ∀ t ≥ 0, ∀ x, V x = 0 → V (F t x) = 0)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (zeroFlow F V keep)) := by
  apply Continuous.subtype_mk
  exact hF.comp ((continuous_fst.max continuous_const).prodMk
    (continuous_subtype_val.comp continuous_snd))

omit [MetricSpace X] [CompactSpace X] in
theorem zeroFlow_add (F : ℝ → X → X) (V : X → ℝ)
    (keep : ∀ t ≥ 0, ∀ x, V x = 0 → V (F t x) = 0)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x) :
    ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, zeroFlow F V keep s (zeroFlow F V keep t x) =
      zeroFlow F V keep (t+s) x := by
  intro s hs t ht x
  apply Subtype.ext
  change F (max s 0) (F (max t 0) x.val) = F (max (t+s) 0) x.val
  rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg ht hs)]
  exact hadd s hs t ht x.val

/-- A complete compact-flow persistence criterion from invariant
probabilities on the zero boundary. It does not assume a positive finite
return or uniform lower bound: both are constructed from the mean condition. -/
theorem flow_persistence_of_boundary_means [MeasurableSpace X] [BorelSpace X]
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (V : X → ℝ) (hV : Continuous V) (hn : ∀ x, 0 ≤ V x) (g : X →ᵇ ℝ)
    (evolve : ∀ t ≥ 0, ∀ x, V (F t x) = V x * Real.exp (∫ s in (0:ℝ)..t, g (F s x)))
    (hmean : ∀ μ : ProbabilityMeasure {x // V x = 0},
      (∀ t ≥ 0, MeasurePreserving (zeroFlow F V (zero_preserved F V g evolve) t) μ μ) →
      0 < ∫ x, g x.val ∂(μ : Measure {x // V x = 0})) :
    ∃ δ > (0:ℝ), ∀ x, 0 < V x → ∀ᶠ t : ℝ in atTop, δ ≤ V (F t x) := by
  let : CompactSpace {x // V x = 0} := isCompact_iff_compactSpace.mp (isClosed_eq hV continuous_const).isCompact
  let G := zeroFlow F V (zero_preserved F V g evolve)
  have hG : Continuous (Function.uncurry G) := zeroFlow_continuous F V _ hF
  let k : {x // V x = 0} →ᵇ ℝ := g.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨T,hT,hgain⟩ := exists_positive_block G
    (fun x => hG.comp (continuous_id.prodMk continuous_const))
    (fun t _ => hG.comp (continuous_const.prodMk continuous_id))
    (zeroFlow_add F V _ hadd) k 0 hmean
  apply flow_persistence_of_boundary_block F hF h0 hadd V hV hn g evolve hT
  intro x hx
  have h := hgain ⟨x,hx⟩
  have heq : (∫ t in (0:ℝ)..T, k (G t ⟨x,hx⟩)) = ∫ t in (0:ℝ)..T, g (F t x) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    change g (F (max t 0) x) = g (F t x)
    rw [max_eq_left ht.1]
  rwa [heq] at h

/-- The actual population ODE supplies the multiplier required by the
repulsion theorem for a product with natural weights. -/
theorem monomial_persistence_of_boundary_block {ι : Type*} [Fintype ι]
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (q : ι → ℕ) (v g : ι → X →ᵇ ℝ) (hn : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t > 0, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * g i (F t x)) t)
    {T : ℝ} (hT : 0 < T)
    (boundary : ∀ x, (∏ i, v i x ^ q i) = 0 →
      0 < ∫ t in (0:ℝ)..T, ∑ i, (q i:ℝ)*g i (F t x)) :
    ∃ δ > (0:ℝ), ∀ x, (∀ i, 0 < v i x) →
      ∀ᶠ t : ℝ in atTop, δ ≤ ∏ i, v i (F t x) ^ q i := by
  let V := fun x => ∏ i, v i x ^ q i
  let G : X →ᵇ ℝ := ∑ i, (q i:ℝ) • g i
  have hV : Continuous V := continuous_finsetProd _ (fun i _ => (v i).continuous.pow (q i))
  have hG (x : X) : G x = ∑ i, (q i:ℝ)*g i x := by simp [G]
  have evolve (t : ℝ) (ht : 0 ≤ t) (x : X) :
      V (F t x) = V x * Real.exp (∫ s in (0:ℝ)..t, G (F s x)) := by
    have path (i : ι) : Continuous fun t => v i (F t x) :=
      (v i).continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
    have rates (i : ι) : Continuous fun t => g i (F t x) :=
      (g i).continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
    simpa only [V,h0,hG] using TerminalTrap.monomial_evolution q
      (fun i t => v i (F t x)) (fun i t => g i (F t x)) path rates ht
      (fun i t ht => hode i x t ht.1)
  obtain ⟨δ,hδ,hbound⟩ := flow_persistence_of_boundary_block F hF h0 hadd V hV
    (fun x => Finset.prod_nonneg (fun i _ => pow_nonneg (hn i x) _)) G evolve hT
    (by simpa only [V,hG] using boundary)
  exact ⟨δ,hδ,fun x hx => hbound x (Finset.prod_pos (fun i _ => pow_pos (hx i) _))⟩

/-- A positive lower bound on a full monomial inside a compact population
space gives one common positive lower bound on every coordinate. -/
theorem coordinates_of_monomial {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) (v : ι → X →ᵇ ℝ)
    (hn : ∀ i x, 0 ≤ v i x) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ x, η ≤ (∏ i, v i x ^ q i) → ∀ i, δ ≤ v i x := by
  classical
  let V := fun x => ∏ i, v i x ^ q i
  have hV : Continuous V := continuous_finsetProd _ (fun i _ => (v i).continuous.pow (q i))
  have hc : IsCompact {x | η ≤ V x} := (isClosed_le continuous_const hV).isCompact
  have hpos (i : ι) (x : X) (hx : η ≤ V x) : 0 < v i x := by
    apply lt_of_le_of_ne (hn i x)
    intro heq
    have hz : V x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← heq, zero_pow (hq i).ne'])
    linarith
  choose d hd hbound using fun i => hc.exists_forall_le' (v i).continuous.continuousOn
    (a := (0:ℝ)) (fun x hx => hpos i x hx)
  let δ := Finset.univ.inf' Finset.univ_nonempty d
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => hd i)
  refine ⟨δ,hδ,fun x hx i => ?_⟩
  exact (Finset.inf'_le d (Finset.mem_univ i)).trans (hbound i x hx)

end
end Maths.SixSpeciesClassification.BoundaryRepulsion
