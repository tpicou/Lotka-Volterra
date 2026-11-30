import Maths.SixSpeciesClassification.RelativeFacePersistence

/-! The closed resident face of the actual original box flow, with
explicit compact phase space, populations and derivative laws. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.ClosedFaceFlow
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces ResidentMeanBridge
noncomputable section

def outsideSum (U : State) (S : Face) (z : CompactBoxFlow.Box U) : ℝ :=
  ∑ i ∈ Finset.univ \ S, ProfileACompactFlow.populations U i z

theorem continuous_outsideSum (U : State) (S : Face) : Continuous (outsideSum U S) :=
  continuous_finsetSum _ (fun i _ => (ProfileACompactFlow.populations U i).continuous)

abbrev Space (U : State) (S : Face) := {z : CompactBoxFlow.Box U // outsideSum U S z = 0}

instance (U : State) (S : Face) : CompactSpace (Space U S) :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_outsideSum U S) continuous_const).isCompact

theorem zero_iff (U : State) (S : Face) (z : CompactBoxFlow.Box U) :
    outsideSum U S z = 0 ↔ ∀ i, i ∉ S → z.val i = 0 := by
  dsimp only [outsideSum]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => ProfileACompactFlow.populations_nonnegative U i z)]
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
  rfl

private theorem preserve (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (i : Fin 6) (t : ℝ) (ht : 0 ≤ t) (z : CompactBoxFlow.Box U)
    (hz : z.val i = 0) : (model.flow t z).val i = 0 := by
  let v := ProfileACompactFlow.populations U
  let g := ProfileAPermanenceCriterion.rates B r U
  have path : Continuous fun s => v i (model.flow s z) :=
    (v i).continuous.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
  have rate : Continuous fun s => g i (model.flow s z) :=
    (g i).continuous.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
  have he := TerminalTrap.coordinate_evolution
    (fun s => v i (model.flow s z)) (fun s => g i (model.flow s z)) path rate ht
    (fun s hs => ProfileACompactFlow.populations_ode B r U model i z s hs.1)
  have hz' : v i z = 0 := hz
  rw [model.zero,hz',zero_mul] at he
  exact he

theorem keep (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (S : Face) :
    ∀ t ≥ 0, ∀ z, outsideSum U S z = 0 → outsideSum U S (model.flow t z) = 0 := by
  intro t ht z hz
  apply (zero_iff U S _).mpr
  intro i hi
  exact preserve B r U model i t ht z ((zero_iff U S z).mp hz i hi)

def flow (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (S : Face) :
    ℝ → Space U S → Space U S :=
  BoundaryRepulsion.zeroFlow model.flow (outsideSum U S) (keep B r U model S)

theorem flow_val (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (S : Face)
    (t : ℝ) (ht : 0 ≤ t) (z : Space U S) :
    (flow B r U model S t z).val = model.flow t z.val := by
  simp only [flow,BoundaryRepulsion.zeroFlow,max_eq_left ht]

theorem continuous_flow (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (S : Face) :
    Continuous (Function.uncurry (flow B r U model S)) :=
  BoundaryRepulsion.zeroFlow_continuous _ _ _ model.continuous

theorem flow_zero (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (S : Face)
    (z : Space U S) : flow B r U model S 0 z = z := by
  apply Subtype.ext
  rw [flow_val B r U model S 0 le_rfl,model.zero]

theorem flow_add (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (S : Face) :
    ∀ s ≥ 0, ∀ t ≥ 0, ∀ z, flow B r U model S s (flow B r U model S t z) =
      flow B r U model S (t+s) z :=
  BoundaryRepulsion.zeroFlow_add _ _ _ model.add

def populations (U : State) (S : Face) (i : Fin 6) : Space U S →ᵇ ℝ :=
  (ProfileACompactFlow.populations U i).compContinuous ⟨Subtype.val,continuous_subtype_val⟩

theorem populations_ode (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (S : Face)
    (i : Fin 6) (z : Space U S) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => populations U S i (flow B r U model S s z))
      (populations U S i (flow B r U model S t z) *
        affineGrowth B r (fun j => populations U S j (flow B r U model S t z)) i) t := by
  have pval (j : Fin 6) (y : Space U S) :
      populations U S j y = ProfileACompactFlow.populations U j y.val := rfl
  have heq : (fun s => populations U S i (flow B r U model S s z)) =ᶠ[𝓝 t]
      (fun s => ProfileACompactFlow.populations U i (model.flow s z.val)) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    change ProfileACompactFlow.populations U i (model.flow (max s 0) z.val) = _
    rw [max_eq_left hs.le]
  have hd := (ProfileACompactFlow.populations_ode B r U model i z.val t ht).congr_of_eventuallyEq heq
  simpa only [pval,flow,BoundaryRepulsion.zeroFlow,max_eq_left ht.le] using hd

end
end Maths.SixSpeciesClassification.ClosedFaceFlow
