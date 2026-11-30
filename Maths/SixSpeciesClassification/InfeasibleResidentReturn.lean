import Maths.SixSpeciesClassification.ProfileAResidentIsolationFlow

/-! Infeasible resident faces have no interior forward or backward return
limit for an actual complete box-flow path. The inverse resident logarithm
is strictly decreasing; no recurrent-component classification is assumed. -/

open Set Filter Function Topology MeasureTheory

namespace Maths.SixSpeciesClassification.InfeasibleResidentReturn
open Matrix ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ActualCorrectedProduct
noncomputable section

def ExactInterior (I : Face) (x : State) : Prop :=
  (∀ j, j ∈ I → 0 < x j) ∧ (∀ j, j ∉ I → x j = 0)

def inverseLog (B : Interaction) (I : Face) (i : I) (x : State) : ℝ :=
  ∑ j : I, (faceMatrix B I)⁻¹ i j * Real.log (x j)

theorem inverse_growth_of_principal (B : Interaction) (r : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) (i : I) (x : State) (outside : ∀ j, j ∉ I → x j = 0) :
    (∑ j : I, (faceMatrix B I)⁻¹ i j * growth B r x j) =
      formalFace B r I i - x i := by
  have hinv : (faceMatrix B I)⁻¹ * faceMatrix B I = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (faceMatrix_det_pos_of_principal B hB I).ne')
  have rates : (fun j : I => growth B r x j) =
      (fun j : I => r j) - faceMatrix B I *ᵥ (fun j : I => x j) := by
    funext j
    rw [Pi.sub_apply,faceMatrix_mulVec B I x outside j]
    simp only [growth]
    ring
  change ((faceMatrix B I)⁻¹ *ᵥ (fun j : I => growth B r x j)) i = _
  rw [rates,Matrix.mulVec_sub,Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec,
    Pi.sub_apply,formalFace_present]
  rfl

theorem inverse_growth (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (I : Face) (i : I) (x : State) (outside : ∀ j, j ∉ I → x j = 0) :
    (∑ j : I, (faceMatrix B I)⁻¹ i j * growth B r x j) =
      formalFace B r I i - x i :=
  inverse_growth_of_principal B r (ProfileAPrincipalMinors.original_principal_positive B hB) I i x outside

theorem inverseLog_continuousAt (B : Interaction) (I : Face) (i : I) (x : State)
    (positive : ∀ j, j ∈ I → 0 < x j) : ContinuousAt (inverseLog B I i) x := by
  apply tendsto_finsetSum
  intro j _
  exact continuousAt_const.mul ((continuous_apply (j : Fin 6)).continuousAt.log
    (positive j j.property).ne')

theorem inverseLog_derivative_of_principal (B : Interaction) (r : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) (i : I) (x : ℝ → State) (t : ℝ)
    (ode : ∀ j, HasDerivAt (fun s => x s j) (x t j * growth B r (x t) j) t)
    (positive : ∀ j, j ∈ I → 0 < x t j)
    (outside : ∀ j, j ∉ I → x t j = 0) :
    HasDerivAt (fun s => inverseLog B I i (x s)) (formalFace B r I i - x t i) t := by
  have logs (j : I) : HasDerivAt (fun s => Real.log (x s j)) (growth B r (x t) j) t := by
    convert (ode j).log (positive j j.property).ne' using 1
    field_simp [(positive j j.property).ne']
  have derivative := HasDerivAt.fun_sum
    (u := Finset.univ) (fun j _ => (logs j).const_mul ((faceMatrix B I)⁻¹ i j))
  rw [inverse_growth_of_principal B r hB I i (x t) outside] at derivative
  exact derivative

theorem inverseLog_derivative (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (I : Face) (i : I) (x : ℝ → State) (t : ℝ)
    (ode : ∀ j, HasDerivAt (fun s => x s j) (x t j * growth B r (x t) j) t)
    (positive : ∀ j, j ∈ I → 0 < x t j)
    (outside : ∀ j, j ∉ I → x t j = 0) :
    HasDerivAt (fun s => inverseLog B I i (x s)) (formalFace B r I i - x t i) t :=
  inverseLog_derivative_of_principal B r (ProfileAPrincipalMinors.original_principal_positive B hB) I i x
    t ode positive outside

/-- A decreasing observable cannot have an interior return limit where a
fixed forward step strictly decreases that same continuous observable.
The return times may tend either to positive or to negative infinity. -/
theorem no_return_of_step_drop {X : Type*} [TopologicalSpace X]
    (F : X → X) (L : X → ℝ) (path : ℝ → X) (T : ℝ)
    (step : ∀ t, path (t+T) = F (path t))
    (anti : Antitone (fun t => L (path t))) (y : X)
    (hF : ContinuousAt F y) (hL : ContinuousAt L y)
    (hLF : ContinuousAt L (F y)) (drop : L (F y) < L y)
    (times : ℕ → ℝ)
    (direction : Tendsto times atTop atTop ∨ Tendsto times atTop atBot) :
    ¬ Tendsto (fun n => path (times n)) atTop (𝓝 y) := by
  intro returns
  have original := hL.tendsto.comp returns
  have shifted : Tendsto (fun n => L (path (times n+T))) atTop (𝓝 (L (F y))) := by
    simpa only [step,Function.comp_def] using hLF.tendsto.comp (hF.tendsto.comp returns)
  have contradiction : L y ≤ L (F y) := by
    rcases direction with forward | backward
    · have lower (n : ℕ) : L y ≤ L (path (times n+T)) := by
        apply le_of_tendsto_of_tendsto original tendsto_const_nhds
        filter_upwards [forward.eventually (eventually_ge_atTop (times n+T))] with m hm
        exact anti hm
      exact le_of_tendsto_of_tendsto tendsto_const_nhds shifted (Eventually.of_forall lower)
    · have upper (n : ℕ) : L (path (times n)) ≤ L (F y) := by
        apply le_of_tendsto_of_tendsto tendsto_const_nhds shifted
        filter_upwards [backward.eventually (eventually_le_atBot (times n-T))] with m hm
        exact anti (by linarith : times m+T ≤ times n)
      exact le_of_tendsto_of_tendsto original tendsto_const_nhds (Eventually.of_forall upper)
  exact drop.not_ge contradiction

private theorem model_multiplier (B : Interaction) (r upper : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) upper)
    (z : CompactBoxFlow.Box upper) (i : Fin 6) (t : ℝ) (ht : 0 ≤ t) :
    ∃ a > (0:ℝ), (model.flow t z).val i = z.val i * a := by
  let x := fun s => (model.flow s z).val i
  let g := fun s => growth B r (model.flow s z).val i
  have continuous_state : Continuous (fun s => (model.flow s z).val) :=
    continuous_subtype_val.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
  have hx : Continuous x := (continuous_apply i).comp continuous_state
  have hg : Continuous g :=
    continuous_const.add (continuous_finsetSum _ (fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_state)))
  have ode (s : ℝ) (hs : 0 < s) : HasDerivAt x (x s * g s) s :=
    hasDerivAt_pi.mp (model.deriv z s hs) i
  have evolution := TerminalTrap.coordinate_evolution x g hx hg ht (fun s hs => ode s hs.1)
  exact ⟨Real.exp (∫ s in (0:ℝ)..t, g s),Real.exp_pos _,by simpa only [x,model.zero] using evolution⟩

theorem model_exact_interior (B : Interaction) (r upper : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) upper)
    (I : Face) (z : CompactBoxFlow.Box upper) (hz : ExactInterior I z.val)
    (t : ℝ) (ht : 0 ≤ t) : ExactInterior I (model.flow t z).val := by
  constructor
  · intro j hj
    obtain ⟨a,ha,he⟩ := model_multiplier B r upper model z j t ht
    rw [he]
    exact mul_pos (hz.1 j hj) ha
  · intro j hj
    obtain ⟨a,ha,he⟩ := model_multiplier B r upper model z j t ht
    rw [he,hz.2 j hj,zero_mul]

theorem model_log_step_drop_of_principal (B : Interaction) (r upper : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) upper)
    (I : Face) (i : I) (infeasible : formalFace B r I i ≤ 0)
    (z : CompactBoxFlow.Box upper) (hz : ExactInterior I z.val) :
    inverseLog B I i (model.flow 1 z).val < inverseLog B I i z.val := by
  let x := fun t => (model.flow t z).val
  have exact_face (t : ℝ) (ht : 0 ≤ t) : ExactInterior I (x t) :=
    model_exact_interior B r upper model I z hz t ht
  have continuous_state : Continuous x :=
    continuous_subtype_val.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
  have cont : ContinuousOn (fun t => inverseLog B I i (x t)) (Icc 0 1) := by
    intro t ht
    exact ((inverseLog_continuousAt B I i (x t) (exact_face t ht.1).1).comp
      continuous_state.continuousAt).continuousWithinAt
  have anti : StrictAntiOn (fun t => inverseLog B I i (x t)) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cont
    intro t ht
    rw [interior_Icc] at ht
    have derivative := inverseLog_derivative_of_principal B r hB I i x t
      (fun j => hasDerivAt_pi.mp (model.deriv z t ht.1) j)
      (exact_face t ht.1.le).1 (exact_face t ht.1.le).2
    rw [derivative.deriv]
    have hp := (exact_face t ht.1.le).1 i i.property
    linarith
  have := anti (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (1:ℝ) ∈ Icc 0 1) zero_lt_one
  simpa only [x,model.zero] using this

theorem model_log_step_drop (B : Interaction) (r upper : State)
    (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) upper)
    (I : Face) (i : I) (infeasible : formalFace B r I i ≤ 0)
    (z : CompactBoxFlow.Box upper) (hz : ExactInterior I z.val) :
    inverseLog B I i (model.flow 1 z).val < inverseLog B I i z.val :=
  model_log_step_drop_of_principal B r upper (ProfileAPrincipalMinors.original_principal_positive B hB)
    model I i infeasible z hz

/-- An infeasible resident coordinate excludes every interior forward or
backward return limit of an actual complete path on that exact face. -/
theorem no_interior_return_of_principal (B : Interaction) (r upper : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) upper)
    (I : Face) (i : I) (infeasible : formalFace B r I i ≤ 0)
    (path : ℝ → CompactBoxFlow.Box upper)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (initial : ExactInterior I (path 0).val)
    (y : CompactBoxFlow.Box upper) (hy : ExactInterior I y.val)
    (times : ℕ → ℝ)
    (direction : Tendsto times atTop atTop ∨ Tendsto times atTop atBot) :
    ¬ Tendsto (fun n => path (times n)) atTop (𝓝 y) := by
  have ode := ProfileAResidentIsolationFlow.complete_path_ode B r upper model path complete
  have exact_face (t : ℝ) : ExactInterior I (path t).val := by
    constructor
    · intro j hj
      exact coordinate_positive B r (fun t => (path t).val) ode
        (fun t j => (path t).property.1 j) j (initial.1 j hj) t
    · intro j hj
      exact (coordinate_zero_iff B r (fun t => (path t).val) ode j t 0).mpr (initial.2 j hj)
  let L := fun z : CompactBoxFlow.Box upper => inverseLog B I i z.val
  have anti : Antitone (fun t => L (path t)) := by
    apply antitone_of_hasDerivAt_nonpos
      (fun t => inverseLog_derivative_of_principal B r hB I i (fun t => (path t).val) t
        (fun j => ode j t) (exact_face t).1 (exact_face t).2)
    intro t
    have hp := (exact_face t).1 i i.property
    change formalFace B r I i - (path t).val i ≤ 0
    linarith
  apply no_return_of_step_drop (model.flow 1) L path 1
    (fun t => (complete t 1 zero_le_one).symm) anti y
    (model.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    ((inverseLog_continuousAt B I i y.val hy.1).comp continuous_subtype_val.continuousAt)
    ((inverseLog_continuousAt B I i (model.flow 1 y).val
      (model_exact_interior B r upper model I y hy 1 zero_le_one).1).comp
        continuous_subtype_val.continuousAt)
    (model_log_step_drop_of_principal B r upper hB model I i infeasible y hy) times direction

theorem no_interior_return (B : Interaction) (r upper : State)
    (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) upper)
    (I : Face) (i : I) (infeasible : formalFace B r I i ≤ 0)
    (path : ℝ → CompactBoxFlow.Box upper)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (initial : ExactInterior I (path 0).val)
    (y : CompactBoxFlow.Box upper) (hy : ExactInterior I y.val)
    (times : ℕ → ℝ)
    (direction : Tendsto times atTop atTop ∨ Tendsto times atTop atBot) :
    ¬ Tendsto (fun n => path (times n)) atTop (𝓝 y) :=
  no_interior_return_of_principal B r upper (ProfileAPrincipalMinors.original_principal_positive B hB)
    model I i infeasible path complete initial y hy times direction

end
end Maths.SixSpeciesClassification.InfeasibleResidentReturn
