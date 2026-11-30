import Maths.SixSpeciesClassification.CompactBoxFlow
import Maths.SixSpeciesClassification.DissipativeBox
import Maths.SixSpeciesClassification.ProfileADissipative
import Maths.SixSpeciesClassification.InvariantPhysicalMeans

/-! Construct the compact dynamical setting for arbitrary original profile A
coefficients. Every supplied positive trajectory eventually agrees with this
single compact semiflow. The resident-mean machinery now applies to an actual
constructed LV flow, rather than to a postulated ambient system. The boundary
coverage and persistence conclusion are deliberately not assumed here. -/
namespace Maths.SixSpeciesClassification.ProfileACompactFlow
open Maths.Counterexample Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section

def vectorField (B : Interaction) (r : State) (z : State) : State :=
  fun i => z i * perCapita B r z i

theorem smooth_vectorField (B : Interaction) (r : State) :
    ContDiff ℝ 1 (vectorField B r) := by
  apply contDiff_pi.mpr
  intro i
  dsimp [vectorField, perCapita]
  fun_prop

theorem solution_iff (B : Interaction) (r : State) (x : ℝ → State) :
    Solution B r x ↔ CompactBoxFlow.ForwardSolution (vectorField B r) x := by
  constructor
  · intro hx t ht
    exact hasDerivAt_pi.mpr (hx t ht)
  · intro hx t ht
    exact hasDerivAt_pi.mp (hx t ht)

/-- For any prescribed size, an actual compact LV semiflow is constructed.
This holds for every positively ranked realization without an equilibrium. -/
theorem exists_ranked_model (B : Interaction) (r lower : State) (rank : Fin 6 → ℕ)
    (hrank : DissipativeBounds.PositiveRanked B rank) (hdiag : ∀ i, B i i < 0) :
    ∃ U : State, (∀ i, 0 < U i ∧ lower i ≤ U i) ∧
      Nonempty (CompactBoxFlow.Model (vectorField B r) U) := by
  obtain ⟨U,hU,hinward⟩ := DissipativeBox.exists_inward_box B r lower rank hrank hdiag
  refine ⟨U,hU, CompactBoxFlow.exists_model (vectorField B r) (smooth_vectorField B r) U
    (fun i => (hU i).1.le) ?_ ?_⟩
  · intro y hy i hi
    simp [vectorField,hi]
  · intro y hy i hi
    apply mul_nonpos_of_nonneg_of_nonpos (hy.1 i)
    exact (hinward y (fun j => ⟨hy.1 j,hy.2 j⟩) i hi).trans (by norm_num)

/-- A single box captures the tails for every positive trajectory of a ranked system. -/
theorem exists_ranked_absorbing_model (B : Interaction) (r : State) (rank : Fin 6 → ℕ)
    (hrank : DissipativeBounds.PositiveRanked B rank) (hdiag : ∀ i, B i i < 0) :
    ∃ U : State, (∀ i, 0 < U i) ∧
      ∃ model : CompactBoxFlow.Model (vectorField B r) U,
      ∀ x : ℝ → State, (∀ i, 0 < x 0 i) → Solution B r x →
        ∃ T : ℝ, 0 ≤ T ∧ ∃ z : CompactBoxFlow.Box U,
          (∀ i, 0 < z.val i) ∧ ∀ t ≥ 0, x (T+t) = (model.flow t z).val := by
  obtain ⟨M,hM,hupper⟩ := DissipativeBounds.uniform_eventual_upper B r rank hrank hdiag
  obtain ⟨U,hU,⟨model⟩⟩ := exists_ranked_model B r (fun _ => M) rank hrank hdiag
  refine ⟨U,fun i => (hU i).1,model,?_⟩
  intro x hinit hx
  obtain ⟨T0,hT0⟩ := eventually_atTop.mp (hupper x hinit hx)
  let T := max T0 0
  have hT : 0 ≤ T := le_max_right _ _
  have hbound := hT0 T (le_max_left _ _)
  let z : CompactBoxFlow.Box U := ⟨x T, fun i => (hbound i).1.le,
    fun i => (hbound i).2.le.trans (hU i).2⟩
  refine ⟨T,hT,z,fun i => (hbound i).1,?_⟩
  have hshift : CompactBoxFlow.ForwardSolution (vectorField B r) (fun t => x (T+t)) := by
    apply (solution_iff B r _).mp
    intro t ht i
    simpa only [Function.comp_def, mul_one] using
      (hx (T+t) (add_nonneg hT ht) i).comp t ((hasDerivAt_id t).const_add T)
  exact model.agrees (fun t => x (T+t)) hshift z (by simp [z])

theorem exists_absorbing_model (B : Interaction) (r : State)
    (hB : ProfileARealization.RealizesCanonical B) :
    ∃ U : State, (∀ i, 0 < U i) ∧
      ∃ model : CompactBoxFlow.Model (vectorField B r) U,
      ∀ x : ℝ → State, (∀ i, 0 < x 0 i) → Solution B r x →
        ∃ T : ℝ, 0 ≤ T ∧ ∃ z : CompactBoxFlow.Box U,
          (∀ i, 0 < z.val i) ∧ ∀ t ≥ 0, x (T+t) = (model.flow t z).val :=
  exists_ranked_absorbing_model B r ProfileADissipative.rank
    (ProfileADissipative.realization_positive_ranked B hB) (ProfileARealization.diagonal_negative B hB)

def populations (U : State) (i : Fin 6) : CompactBoxFlow.Box U →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => z.val i, (continuous_apply i).comp continuous_subtype_val⟩

theorem populations_nonnegative (U : State) (i : Fin 6) (z : CompactBoxFlow.Box U) :
    0 ≤ populations U i z := z.property.1 i

theorem populations_ode (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (i : Fin 6) (z : CompactBoxFlow.Box U) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => populations U i (model.flow s z))
      (populations U i (model.flow t z) *
        ResidentMeanBridge.affineGrowth B r (fun j => populations U j (model.flow t z)) i) t :=
  hasDerivAt_pi.mp (model.deriv z t ht) i

/-- All positive-mass cells of an invariant probability on the constructed
box supply physical face means and reconstruct the actual growth integrals.
The compact flow and population ODE are discharged by the construction. -/
theorem invariant_physical_decomposition (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ) :
    (∀ S, 0 ≤ InvariantPhysicalMeans.weight μ (populations U) S) ∧
    (∑ S, InvariantPhysicalMeans.weight μ (populations U) S = 1) ∧
    (∀ S, 0 < InvariantPhysicalMeans.weight μ (populations U) S →
      (∀ i ∈ S, 0 < InvariantPhysicalMeans.faceMean μ (populations U) S i ∧
        perCapita B r (InvariantPhysicalMeans.faceMean μ (populations U) S) i = 0) ∧
      (∀ i ∉ S, InvariantPhysicalMeans.faceMean μ (populations U) S i = 0)) ∧
    (∀ i, (∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) =
      ∑ S, InvariantPhysicalMeans.weight μ (populations U) S *
        perCapita B r (InvariantPhysicalMeans.faceMean μ (populations U) S) i) := by
  simpa only [one_mul, ResidentMeanBridge.affineGrowth, perCapita,
    populations, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using
    InvariantPhysicalMeans.finite_physical_mean_decomposition μ (populations U)
      model.flow model.continuous model.zero hinv B r (fun _ => 1)
      (by intro i; norm_num) (populations_nonnegative U)
      (by intro i x t ht; simpa only [one_mul] using populations_ode B r U model i x t ht.1)

end
end Maths.SixSpeciesClassification.ProfileACompactFlow
