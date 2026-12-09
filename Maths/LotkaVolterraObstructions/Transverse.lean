import Maths.LotkaVolterraObstructions.Connections
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The four-node transverse contraction estimate for arbitrary relay length.
Adapted from Maths/Counterexample/Attraction.lean at 7260b21 in the public repository. -/
namespace RelayChain.Transverse
open Family Set MeasureTheory Filter Topology
noncomputable section
variable {m : ℕ}
set_option maxHeartbeats 1200000

def transverseRate (x : State m) : ℝ :=
  200 * rate x (.inl 3) + 17 * rate x (.inl 1) +
    88 * rate x (.inl 4) + 2620 * rate x (.inl 2)

theorem transverseRate_at_cycleNode (k : Fin 4) :
    transverseRate (node m k) ≤ -(1/3 : ℝ) := by
  fin_cases k <;> norm_num [transverseRate, node_rate, invasionTable]

theorem continuous_transverseRate : Continuous (@transverseRate m) := by
  unfold transverseRate
  exact (((continuous_const.mul (smooth_rate _ _).continuous).add
    (continuous_const.mul (smooth_rate _ _).continuous)).add
    (continuous_const.mul (smooth_rate _ _).continuous)).add
    (continuous_const.mul (smooth_rate _ _).continuous)

/-- Uniform finite-time transverse drift along an entire connection, including
arbitrary shifts of the origin of time. The connection only needs to be a
continuous path with the two indicated limits. Positive drift in its middle
contributes a finite budget independent of the interval's position or length. -/
theorem connection_transverse_budget (path : ℝ → State m) (hpath : Continuous path)
    (j k : Fin 4) (hj : Tendsto path atBot (𝓝 (node m j)))
    (hk : Tendsto path atTop (𝓝 (node m k))) :
    ∃ B : ℝ, ∀ a b : ℝ, a ≤ b →
      (∫ s in a..b, transverseRate (path s)) ≤ B - (b-a)/6 := by
  let g := fun t => transverseRate (path t)
  have hg : Continuous g := continuous_transverseRate.comp hpath
  have hb := continuous_transverseRate.continuousAt.tendsto.comp hj
  have ht := continuous_transverseRate.continuousAt.tendsto.comp hk
  obtain ⟨lo, hlo⟩ := eventually_atBot.mp ((tendsto_order.mp hb).2 (-(1/6 : ℝ))
    (by linarith [transverseRate_at_cycleNode (m := m) j]))
  obtain ⟨hi, hhi⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (-(1/6 : ℝ))
    (by linarith [transverseRate_at_cycleNode (m := m) k]))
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
theorem common_window_on_connections (edge : Fin 4 → ℝ → State m) (next : Fin 4 → Fin 4)
    (hc : ∀ k, Continuous (edge k))
    (hsrc : ∀ k, Tendsto (edge k) atBot (𝓝 (node m k)))
    (htgt : ∀ k, Tendsto (edge k) atTop (𝓝 (node m (next k)))) :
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
def transverseProduct (x : State m) : ℝ := x (.inl 3)^200 * x (.inl 1)^17 * x (.inl 4)^88 * x (.inl 2)^2620

theorem continuous_transverseProduct : Continuous (@transverseProduct m) := by
  unfold transverseProduct
  fun_prop

private theorem product_deriv (x : ℝ → State m) (t : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t) :
    HasDerivAt (fun s => transverseProduct (x s))
      (transverseProduct (x t) * transverseRate (x t)) t := by
  have hp (i : Species m) (n : ℕ) : HasDerivAt (fun s => (x s i)^(n+1))
      (((n+1 : ℕ) : ℝ) * (x t i)^(n+1) * rate (x t) i) t := by
    convert (hx i).pow (n+1) using 1
    simp [field, pow_succ]
    ring
  convert (((hp (.inl 3) 199).mul (hp (.inl 1) 16)).mul (hp (.inl 4) 87)).mul (hp (.inl 2) 2619) using 1
  · rfl
  · unfold transverseProduct transverseRate
    simp only [Pi.mul_apply]
    push_cast
    ring

/-- Exact evolution of the monomial, also on faces where a logarithm of a
coordinate is undefined. -/

theorem product_evolution {T : ℝ} (hT : 0 ≤ T) (x : ℝ → State m) (hc : Continuous x)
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
    (flow : E → ℝ → State m) (hflow : Continuous (Function.uncurry flow))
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
    (flow : E → ℝ → State m) (hflow : Continuous (Function.uncurry flow))
    (edge : Fin 4 → ℝ → State m) (param : Fin 4 → ℝ → E) (next : Fin 4 → Fin 4)
    (hc : ∀ k, Continuous (edge k))
    (hsrc : ∀ k, Tendsto (edge k) atBot (𝓝 (node m k)))
    (htgt : ∀ k, Tendsto (edge k) atTop (𝓝 (node m (next k))))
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



/-- Four complete boundary solutions with their true endpoints and a
uniform one-step transverse contraction near their union. -/
def ContractingCycle (m : ℕ) : Prop :=
    ∃ (e : Fin 4 → ℝ → Orthant m) (T : ℝ), 0 < T ∧
      (∀ k t, HasDerivAt (fun s => (e k s).val) (field (e k t).val) t) ∧
      (∀ k t, ∃ i, (e k t).val i = 0) ∧
      (∀ k, Tendsto (fun t => (e k t).val) atBot (𝓝 (node m k))) ∧
      (∀ k, Tendsto (fun t => (e k t).val) atTop (𝓝 (node m (k+1)))) ∧
      ∃ U : Set (Orthant m), IsOpen U ∧ closure (⋃ k, range (e k)) ⊆ U ∧
        ∀ z ∈ U, transverseProduct (flow T z).val ≤
          Real.exp (-(1/2:ℝ)) * transverseProduct z.val

theorem contraction_of_connections
    (h : ∀ k : Fin 4, BoundaryConnection (node m k) (node m (k+1))) :
    ContractingCycle m := by
  choose edge ode bound src tgt using h
  let e := fun k t => (⟨edge k t, (bound k t).1⟩ : Orthant m)
  have shift (k : Fin 4) (a t : ℝ) (ht : 0 ≤ t) :
      (flow t (e k a)).val = edge k (t+a) := by
    rw [flow_val ht]
    apply BoxFlow.forward_unique field (smooth_field m) (orbit_sol (e k a))
      (x := orbit (e k a)) (y := fun s => edge k (s+a)) _ _ ht
    · intro s _
      simpa [Function.comp_def] using (ode k (s+a)).scomp s ((hasDerivAt_id s).add_const a)
    · simp [orbit_zero,e]
  obtain ⟨T,hT,U,hU,hcover,hcontract⟩ := transverse_contraction_from_connections
    (fun (z : Orthant m) (t : ℝ) => (flow t z).val)
    (continuous_subtype_val.comp (continuous_flow.comp continuous_swap)) edge e (·+1)
    (fun k => continuous_iff_continuousAt.mpr fun t => (ode k t).continuousAt) src tgt shift
  refine ⟨e,T,hT,ode,fun k t => (bound k t).2,src,tgt,U,hU,hcover,?_⟩
  intro z hz
  simpa using hcontract z hz (fun i => (flow 0 z).2 i)
    (fun t ht => hasDerivAt_pi.mp (flow_deriv z ht.1))

end
end RelayChain.Transverse
#print axioms RelayChain.Transverse.contraction_of_connections
