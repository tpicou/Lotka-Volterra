import Maths.Counterexample.Certificate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A transverse Lyapunov estimate for the six-species equations

The observable uses the four species that vanish somewhere on the proposed
cycle. Its logarithmic derivative is an affine function of the state. We
bound this derivative on explicit neighborhoods of the four equilibria.
We also quantify the net decrease needed on a sequence of finite time
intervals to force arbitrarily small population densities.

These estimates do not construct the connecting orbits or a trapping
neighborhood of the cycle.
-/

open Set MeasureTheory Filter
open scoped Topology

namespace Maths.Counterexample

noncomputable section

/-- Logarithm of the monomial with exponents given by the characteristic
matrix certificate. It is only used at strictly positive states. -/
def transverseLog (x : State) : ℝ :=
  200 * Real.log (x 3) + 17 * Real.log (x 1) +
    88 * Real.log (x 4) + 2620 * Real.log (x 2)

def transverseRate (x : State) : ℝ :=
  200 * growth x 3 + 17 * growth x 1 + 88 * growth x 4 + 2620 * growth x 2

theorem transverseRate_affine (x : State) :
    transverseRate x = 7847 - 2654 * x 0 - 34 * x 1 - 2620 * x 2 +
      4 * x 3 - 4888 * x 4 + 88 * x 5 := by
  simp [transverseRate, growth, Matrix.cons_val_zero]
  ring

theorem transverseRate_at_cycleNode (k : Fin 4) :
    transverseRate (cycleNode k) ≤ -(1 / 3 : ℝ) := by
  fin_cases k <;> norm_num [transverseRate, growth, cycleNode, Matrix.cons_val_zero,
    Matrix.cons_val_succ]

/-- A uniform open-neighborhood estimate with explicit slack. The four boxes
can be replaced by their closed counterparts of the same radius. -/
theorem transverseRate_near_node (k : Fin 4) (x : State)
    (h : ∀ i, |x i - cycleNode k i| ≤ (1 : ℝ) / 100000) :
    transverseRate x ≤ -(1 / 6 : ℝ) := by
  have hnode := transverseRate_at_cycleNode k
  rw [transverseRate_affine] at hnode ⊢
  linarith [(abs_le.mp (h 0)).1, (abs_le.mp (h 1)).1, (abs_le.mp (h 2)).1,
    (abs_le.mp (h 3)).2, (abs_le.mp (h 4)).1, (abs_le.mp (h 5)).2]

theorem continuous_transverseRate : Continuous transverseRate := by
  have h : transverseRate = fun x : State => 7847 - 2654 * x 0 - 34 * x 1 - 2620 * x 2 +
      4 * x 3 - 4888 * x 4 + 88 * x 5 := funext transverseRate_affine
  rw [h]
  fun_prop

/-- Uniform finite-time transverse drift along an entire connection, including
arbitrary shifts of the origin of time. The connection only needs to be a
continuous path with the two indicated limits. Positive drift in its middle
contributes a finite budget independent of the interval's position or length. -/
theorem connection_transverse_budget (path : ℝ → State) (hpath : Continuous path)
    (j k : Fin 4) (hj : Tendsto path atBot (𝓝 (cycleNode j)))
    (hk : Tendsto path atTop (𝓝 (cycleNode k))) :
    ∃ B : ℝ, ∀ a b : ℝ, a ≤ b →
      (∫ s in a..b, transverseRate (path s)) ≤ B - (b-a)/6 := by
  let g := fun t => transverseRate (path t)
  have hg : Continuous g := continuous_transverseRate.comp hpath
  have hb := continuous_transverseRate.continuousAt.tendsto.comp hj
  have ht := continuous_transverseRate.continuousAt.tendsto.comp hk
  obtain ⟨lo, hlo⟩ := eventually_atBot.mp ((tendsto_order.mp hb).2 (-(1/6 : ℝ))
    (by linarith [transverseRate_at_cycleNode j]))
  obtain ⟨hi, hhi⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (-(1/6 : ℝ))
    (by linarith [transverseRate_at_cycleNode k]))
  let excess := fun t => max (0 : ℝ) (g t + 1/6)
  have hc : Continuous excess := continuous_const.max (hg.add continuous_const)
  have hcut : (Icc lo hi).indicator excess = excess := by
    funext t
    by_cases h : t ∈ Icc lo hi
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      apply Eq.symm
      change max 0 (g t + 1 / 6) = 0
      apply max_eq_left
      by_cases hl : lo ≤ t
      · have h' : hi ≤ t := le_of_not_ge (fun hh => h ⟨hl, hh⟩)
        have hn : g t < -(1/6 : ℝ) := hhi t h'
        linarith
      · have hn : g t < -(1/6 : ℝ) := hlo t (le_of_not_ge hl)
        linarith
  have he : Integrable excess volume := by
    rw [← hcut]
    exact hc.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨∫ t, excess t, ?_⟩
  intro a b hab
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hg.add (show Continuous (fun _ : ℝ => (1/6 : ℝ)) from continuous_const)).intervalIntegrable a b)
    (hc.intervalIntegrable a b) (fun t _ => le_max_right (0 : ℝ) (g t + 1/6))
  change (∫ t in a..b, g t + (1/6 : ℝ)) ≤ (∫ t in a..b, excess t) at h1
  rw [intervalIntegral.integral_add (hg.intervalIntegrable a b)
    (intervalIntegrable_const (c := (1/6 : ℝ)) (μ := volume)),
    intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : (∫ t in a..b, excess t) ≤ ∫ t, excess t := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral he (Eventually.of_forall (fun t => le_max_left _ _))
  change (∫ t in a..b, g t) ≤ _
  linarith

/-- The same finite observation time works at every point of all four
connections, including points arbitrarily close to a saddle. -/
theorem common_window_on_connections (edge : Fin 4 → ℝ → State) (next : Fin 4 → Fin 4)
    (hc : ∀ k, Continuous (edge k))
    (hsrc : ∀ k, Tendsto (edge k) atBot (𝓝 (cycleNode k)))
    (htgt : ∀ k, Tendsto (edge k) atTop (𝓝 (cycleNode (next k)))) :
    ∃ T : ℝ, 0 < T ∧ ∀ k a, (∫ s in a..a+T, transverseRate (edge k s)) ≤ -1 := by
  classical
  choose B hB using fun k => connection_transverse_budget (edge k) (hc k) k
    (next k) (hsrc k) (htgt k)
  let M := max (max (B 0) (B 1)) (max (B 2) (B 3))
  have hM (k : Fin 4) : B k ≤ M := by
    fin_cases k
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let T := 6 * (max M 0 + 1)
  have hT : 0 < T := by dsimp [T]; linarith [le_max_right M 0]
  refine ⟨T, hT, ?_⟩
  intro k a
  have est := hB k a (a+T) (by linarith)
  dsimp [T] at est
  linarith [hM k, le_max_left M 0]

/-- The continuous monomial is defined at the boundary as well. -/
def transverseProduct (x : State) : ℝ := x 3^200 * x 1^17 * x 4^88 * x 2^2620

theorem continuous_transverseProduct : Continuous transverseProduct := by
  unfold transverseProduct
  fun_prop

private theorem product_deriv (x : ℝ → State) (t : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t) :
    HasDerivAt (fun s => transverseProduct (x s))
      (transverseProduct (x t) * transverseRate (x t)) t := by
  have hp (i : Fin 6) (n : ℕ) : HasDerivAt (fun s => (x s i)^(n+1))
      (((n+1 : ℕ) : ℝ) * (x t i)^(n+1) * growth (x t) i) t := by
    convert (hx i).pow (n+1) using 1
    simp [field, pow_succ]
    ring
  convert (((hp 3 199).mul (hp 1 16)).mul (hp 4 87)).mul (hp 2 2619) using 1
  · rfl
  · unfold transverseProduct transverseRate
    simp only [Pi.mul_apply]
    push_cast
    ring

/-- Exact evolution of the monomial, also on faces where a logarithm of a
coordinate is undefined. -/
theorem product_evolution {T : ℝ} (hT : 0 ≤ T) (x : ℝ → State) (hc : Continuous x)
    (hx : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t) :
    transverseProduct (x T) =
      transverseProduct (x 0) * Real.exp (∫ s in (0:ℝ)..T, transverseRate (x s)) := by
  let g := fun t => transverseRate (x t)
  let I := fun t => ∫ s in (0:ℝ)..t, g s
  have hg : Continuous g := continuous_transverseRate.comp hc
  have hz (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => transverseProduct (x s) * Real.exp (-I s)) 0 t := by
    have hI : HasDerivAt I (g t) t := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
    convert (product_deriv x t (hx t ht)).mul hI.neg.exp using 1
    dsimp [g]
    ring
  have hICont : Continuous I := continuous_iff_continuousAt.mpr
    (fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
  have hcont : Continuous (fun s => transverseProduct (x s) * Real.exp (-I s)) :=
    (continuous_transverseProduct.comp hc).mul (Real.continuous_exp.comp hICont.neg)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont.continuousOn hz
    (intervalIntegrable_const (c := (0 : ℝ)))
  have h0 : I 0 = 0 := by simp [I]
  simp only [h0, neg_zero, Real.exp_zero, mul_one, intervalIntegral.integral_zero] at h
  have h' : transverseProduct (x T) * Real.exp (-I T) = transverseProduct (x 0) := by linarith
  change transverseProduct (x T) = transverseProduct (x 0) * Real.exp (I T)
  rw [← h', mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- A strict uniform finite-time bound on G extends to a neighborhood in the
full phase space and gives the multiplicative contraction used by the
compact-block transfer. Joint continuity is in the parameter and real time.
For a forward flow one may extend continuously to negative times by holding
the initial value fixed. The derivative hypotheses are only on the window. -/
theorem contraction_near_cycle {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    (flow : E → ℝ → State) (hflow : Continuous (Function.uncurry flow))
    (G : Set E) (T : ℝ) (hT : 0 ≤ T)
    (hwindow : ∀ z ∈ G, (∫ t in (0:ℝ)..T, transverseRate (flow z t)) ≤ -1) :
    ∃ U : Set E, IsOpen U ∧ G ⊆ U ∧
      ∀ z ∈ U, (∀ i, 0 ≤ flow z 0 i) →
        (∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s => flow z s i) (field (flow z t) i) t) →
        transverseProduct (flow z T) ≤ Real.exp (-(1/2 : ℝ)) * transverseProduct (flow z 0) := by
  let Gt := fun z => ∫ t in (0:ℝ)..T, transverseRate (flow z t)
  have hc : Continuous Gt := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => transverseRate (flow z t)) (μ := volume)
    (continuous_transverseRate.comp hflow) 0 T
  refine ⟨Gt ⁻¹' Iio (-(1/2:ℝ)), isOpen_Iio.preimage hc, ?_, ?_⟩
  · intro z hz
    change Gt z < -(1/2:ℝ)
    have hh : Gt z ≤ -1 := hwindow z hz
    linarith
  · intro z hz hpos hode
    change Gt z < -(1/2:ℝ) at hz
    rw [product_evolution hT (flow z) (hflow.uncurry_left _) hode, mul_comm]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz.le)
    unfold transverseProduct
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hpos _) _)
      (pow_nonneg (hpos _) _)) (pow_nonneg (hpos _) _)) (pow_nonneg (hpos _) _)

/-- Assemble the transverse part of the cycle theorem. The parameter space
can be a nonnegative orthant or a domain of initial conditions. The flow law
is needed here only on the proposed connecting trajectories. Closure includes
both endpoints of every connection. -/
theorem transverse_contraction_from_connections
    {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    (flow : E → ℝ → State) (hflow : Continuous (Function.uncurry flow))
    (edge : Fin 4 → ℝ → State) (param : Fin 4 → ℝ → E) (next : Fin 4 → Fin 4)
    (hc : ∀ k, Continuous (edge k))
    (hsrc : ∀ k, Tendsto (edge k) atBot (𝓝 (cycleNode k)))
    (htgt : ∀ k, Tendsto (edge k) atTop (𝓝 (cycleNode (next k))))
    (htranslate : ∀ k a t, 0 ≤ t → flow (param k a) t = edge k (t+a)) :
    ∃ T : ℝ, 0 < T ∧ ∃ U : Set E, IsOpen U ∧
      closure (⋃ k, range (param k)) ⊆ U ∧
      ∀ z ∈ U, (∀ i, 0 ≤ flow z 0 i) →
        (∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s => flow z s i) (field (flow z t) i) t) →
        transverseProduct (flow z T) ≤ Real.exp (-(1/2 : ℝ)) * transverseProduct (flow z 0) := by
  obtain ⟨T, hT, hwin⟩ := common_window_on_connections edge next hc hsrc htgt
  refine ⟨T, hT, contraction_near_cycle flow hflow _ T hT.le ?_⟩
  let W := fun z => ∫ t in (0:ℝ)..T, transverseRate (flow z t)
  have hW : Continuous W := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => transverseRate (flow z t)) (μ := volume)
    (continuous_transverseRate.comp hflow) 0 T
  change closure (⋃ k, range (param k)) ⊆ W ⁻¹' Iic (-1 : ℝ)
  apply closure_minimal _ (isClosed_Iic.preimage hW)
  intro z hz
  obtain ⟨k, a, rfl⟩ := mem_iUnion.mp hz
  change (∫ t in (0:ℝ)..T, transverseRate (flow (param k a) t)) ≤ -1
  apply le_trans (b := ∫ t in (0:ℝ)..T, transverseRate (edge k (t+a)))
  · apply le_of_eq
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    exact congrArg transverseRate (htranslate k a t ht.1)
  have hshift := intervalIntegral.integral_comp_add_right (f := fun t => transverseRate (edge k t))
    (a := 0) (b := T) a
  simpa [zero_add, add_comm T a] using hshift.trans_le (by simpa [zero_add, add_comm T a] using hwin k a)

/-- Sampled uniform attraction of a compact invariant set lifts to uniform
attraction through all forward real times. The flow laws are imposed only at
nonnegative times. The ambient real-time map may be a continuous extension
of a semiflow, for example by composing time with max(t,0). -/
theorem continuous_time_of_sampled_attraction {E : Type*} [TopologicalSpace E]
    (flow : E → ℝ → E) (hc : Continuous (Function.uncurry flow))
    (hz : ∀ x, flow x 0 = x)
    (ha : ∀ x a b, 0 ≤ a → 0 ≤ b → flow x (a+b) = flow (flow x a) b)
    {G W : Set E} (hG : IsCompact G) (hinv : ∀ x ∈ G, ∀ t, 0 ≤ t → flow x t ∈ G)
    {T : ℝ} (hT : 0 < T)
    (hsamp : ∀ V : Set E, IsOpen V → G ⊆ V →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ W, (fun z => flow z T)^[n] x ∈ V) :
    ∀ O : Set E, IsOpen O → G ⊆ O → ∀ᶠ t : ℝ in atTop, ∀ x ∈ W, flow x t ∈ O := by
  intro O hO hGO
  obtain ⟨V, D, hV, _, hGV, hD, hVD⟩ := generalized_tube_lemma hG
    (isCompact_Icc (a := (0:ℝ)) (b := T)) (hO.preimage hc)
    (fun p hp => hGO (hinv p.1 hp.1 p.2 hp.2.1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsamp V hV hGV)
  apply eventually_atTop.mpr
  refine ⟨(N : ℝ)*T, ?_⟩
  intro t ht x hx
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) hT.le).trans ht
  let n : ℕ := ⌊t/T⌋₊
  have hn : N ≤ n := by
    simpa [n] using Nat.floor_mono ((le_div_iff₀ hT).2 ht)
  have hnt : (n : ℝ)*T ≤ t := (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg ht0 hT.le))
  have hs : t - (n : ℝ)*T ∈ Icc 0 T := by
    have hhigh := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (t/T))
    change t < ((n:ℝ)+1)*T at hhigh
    rw [add_mul, one_mul] at hhigh
    exact ⟨sub_nonneg.mpr hnt, by linarith⟩
  have hit (m : ℕ) : flow x ((m:ℝ)*T) = (fun z => flow z T)^[m] x := by
    induction m with
    | zero => simp [hz]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ha _ _ _ (mul_nonneg (Nat.cast_nonneg _) hT.le) hT.le,
        ih, Function.iterate_succ_apply']
  have hstep := @hVD ((flow x ((n:ℝ)*T)), t - (n:ℝ)*T)
    ⟨by rw [hit]; exact hN n hn x hx, hD hs⟩
  change flow (flow x ((n:ℝ)*T)) (t-(n:ℝ)*T) ∈ O at hstep
  have htadd : (n:ℝ)*T + (t - (n:ℝ)*T) = t := by ring
  rw [← ha _ _ _ (mul_nonneg (Nat.cast_nonneg _) hT.le) hs.1, htadd] at hstep
  exact hstep

/-- Uniform attraction of an open neighborhood, continuity for bounded times,
and invariance give Lyapunov stability as well. -/
theorem stable_of_uniform_attraction {E : Type*} [TopologicalSpace E]
    (flow : E → ℝ → E) (hc : Continuous (Function.uncurry flow))
    {G W : Set E} (hG : IsCompact G) (hW : IsOpen W) (hGW : G ⊆ W)
    (hinv : ∀ x ∈ G, ∀ t, 0 ≤ t → flow x t ∈ G)
    (hattr : ∀ O : Set E, IsOpen O → G ⊆ O →
      ∀ᶠ t : ℝ in atTop, ∀ x ∈ W, flow x t ∈ O) :
    ∀ O : Set E, IsOpen O → G ⊆ O →
      ∃ V : Set E, IsOpen V ∧ G ⊆ V ∧ ∀ x ∈ V, ∀ t, 0 ≤ t → flow x t ∈ O := by
  intro O hO hGO
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hattr O hO hGO)
  obtain ⟨V, D, hV, _, hGV, hD, hVD⟩ := generalized_tube_lemma hG
    (isCompact_Icc (a := (0:ℝ)) (b := T)) (hO.preimage hc)
    (fun p hp => hGO (hinv p.1 hp.1 p.2 hp.2.1))
  refine ⟨V ∩ W, hV.inter hW, fun x hx => ⟨hGV hx, hGW hx⟩, ?_⟩
  intro x hx t ht
  by_cases h : t ≤ T
  · exact @hVD (x,t) ⟨hx.1, hD ⟨ht,h⟩⟩
  · exact hT t (le_of_not_ge h) x hx.2

/-- Relative openness of the basin matters: even if G only contains boundary
points, its basin contains a strictly positive initial state. A single such
initial condition has arbitrarily late dips below every positive threshold.
This contradicts the lower-bound part of permanence. -/
theorem positive_orbit_with_arbitrarily_small_densities
    (flow : {z : State // ∀ i, 0 ≤ z i} → ℝ → {z : State // ∀ i, 0 ≤ z i})
    {G W : Set {z : State // ∀ i, 0 ≤ z i}}
    (hG : G.Nonempty) (hGW : G ⊆ W) (hW : IsOpen W)
    (hboundary : ∀ z ∈ G, ∃ i, z.val i = 0)
    (hattr : ∀ O, IsOpen O → G ⊆ O →
      ∀ᶠ t : ℝ in atTop, ∀ x ∈ W, flow x t ∈ O) :
    ∃ x ∈ W, (∀ i, 0 < x.val i) ∧ ∀ d : ℝ, 0 < d → ∀ T : ℝ,
      ∃ t, T ≤ t ∧ ∃ i, (flow x t).val i < d := by
  obtain ⟨z, hz⟩ := hG
  let p : ℝ → {z : State // ∀ i, 0 ≤ z i} :=
    fun s => ⟨fun i => z.val i + max s 0, fun i => add_nonneg (z.property i) (le_max_right _ _)⟩
  have hp : Continuous p := (continuous_pi
    (fun i => continuous_const.add (continuous_id.max continuous_const))).subtype_mk _
  have hp0 : p 0 = z := by ext i; simp [p]
  have h0 : 0 ∈ p ⁻¹' W := by change p 0 ∈ W; rw [hp0]; exact hGW hz
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (hW.preimage hp) 0 h0
  have hx : p (r/2) ∈ W := by
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    linarith
  refine ⟨p (r/2), hx, ?_, ?_⟩
  · intro i
    change 0 < z.val i + max (r/2) 0
    linarith [z.property i, le_max_left (r/2) 0]
  · intro d hd T
    let O := ⋃ i : Fin 6, {y : {z : State // ∀ j, 0 ≤ z j} | y.val i < d}
    have hO : IsOpen O := isOpen_iUnion (fun i => isOpen_Iio.preimage
      ((continuous_apply i).comp continuous_subtype_val))
    have hGO : G ⊆ O := by
      intro y hy
      obtain ⟨i, hi⟩ := hboundary y hy
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change y.val i < d
      simpa [hi] using hd
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hattr O hO hGO)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show flow (p (r/2)) (max T N) ∈ O from
      hN _ (le_max_right _ _) _ hx)
    exact ⟨max T N, le_max_left _ _, i, hi⟩

/-- The concrete LV equation on each coordinate in classical differentiable form. -/
theorem hasDerivAt_transverseLog (x : ℝ → State) (t : ℝ)
    (hp : ∀ i, 0 < x t i)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t) :
    HasDerivAt (fun s => transverseLog (x s)) (transverseRate (x t)) t := by
  have hlog (i : Fin 6) :
      HasDerivAt (fun s => Real.log (x s i)) (growth (x t) i) t := by
    convert ((hx i).log (hp i).ne') using 1
    change growth (x t) i = x t i * growth (x t) i / x t i
    field_simp [(hp i).ne']
  exact (((((hlog 3).const_mul 200).add ((hlog 1).const_mul 17)).add
    ((hlog 4).const_mul 88)).add ((hlog 2).const_mul 2620))

/-- During a visit to one of the equilibrium neighborhoods the loss in the
logarithm is at least one sixth of the visit duration, uniformly over the
entry point and over the four neighborhoods. -/
theorem transverseLog_visit {a b : ℝ} (hab : a ≤ b) (x : ℝ → State)
    (hp : ∀ t ∈ Icc a b, ∀ i, 0 < x t i)
    (hx : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t)
    (hvisit : ∀ t ∈ Icc a b, ∃ k : Fin 4,
      ∀ i, |x t i - cycleNode k i| ≤ (1 : ℝ) / 100000) :
    transverseLog (x b) - transverseLog (x a) ≤ -(b - a) / 6 := by
  let L := fun t : ℝ => transverseLog (x t) + t / 6
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt L (transverseRate (x t) + 1 / 6) t :=
    (hasDerivAt_transverseLog x t (hp t ht) (hx t ht)).add ((hasDerivAt_id t).div_const 6)
  have hanti : AntitoneOn L (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        obtain ⟨k, h⟩ := hvisit t (interior_subset ht)
        linarith [transverseRate_near_node k (x t) h])
  have h := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp [L] at h
  linarith

/-- The fundamental theorem of calculus transfers any finite-time bound on
weighted per-capita growth to an exact endpoint observable. -/
theorem transverse_integral (x : ℝ → State) {a b : ℝ}
    (hp : ∀ t ∈ uIcc a b, ∀ i, 0 < x t i)
    (hx : ∀ t ∈ uIcc a b, ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t)
    (hint : IntervalIntegrable (fun t => transverseRate (x t)) volume a b) :
    ∫ t in a..b, transverseRate (x t) = transverseLog (x b) - transverseLog (x a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_transverseLog x t (hp t ht) (hx t ht)) hint

/-- If every population exceeds a common threshold, the weighted logarithm
has an explicit lower bound. -/
theorem transverseLog_lower {d : ℝ} (hd : 0 < d) (x : State) (hx : ∀ i, d ≤ x i) :
    2925 * Real.log d ≤ transverseLog x := by
  unfold transverseLog
  linarith [Real.log_le_log hd (hx 1), Real.log_le_log hd (hx 2),
    Real.log_le_log hd (hx 3), Real.log_le_log hd (hx 4)]

/-- One concrete sufficient occupation-time criterion. Arbitrarily long
intervals with weighted average growth at most -1/6 force arbitrarily late
violations of *every* positive lower bound. No upper bound on densities is
needed. The hypothesis on integrated growth is a separate dynamical obligation. -/
theorem arbitrarily_small_of_negative_average (x : ℝ → State)
    (hp : ∀ t, 0 ≤ t → ∀ i, 0 < x t i)
    (hx : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => transverseRate (x s)) volume 0 t)
    (havg : ∀ T : ℝ, ∃ t, T ≤ t ∧ (∫ s in (0 : ℝ)..t, transverseRate (x s)) ≤ -t / 6) :
    ∀ d : ℝ, 0 < d → ∀ T : ℝ, ∃ t, T ≤ t ∧ ∃ i : Fin 6, x t i < d := by
  intro d hd T
  let B : ℝ := 6 * (transverseLog (x 0) - 2925 * Real.log d) + 1
  obtain ⟨t, ht, hdec⟩ := havg (max (max T 0) B)
  have htT : T ≤ t := (le_max_left T 0).trans ((le_max_left _ _).trans ht)
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ((le_max_left _ _).trans ht)
  have htB : B ≤ t := (le_max_right _ _).trans ht
  have hmem (s : ℝ) (hs : s ∈ uIcc 0 t) : 0 ≤ s := by
    rw [uIcc_of_le ht0] at hs
    exact hs.1
  have hcalc := transverse_integral x (a := 0) (b := t)
    (fun s hs => hp s (hmem s hs)) (fun s hs => hx s (hmem s hs)) (hint t ht0)
  refine ⟨t, htT, ?_⟩
  by_contra! hn
  have hlo := transverseLog_lower hd (x t) hn
  dsimp [B] at htB
  linarith

end
end Maths.Counterexample
