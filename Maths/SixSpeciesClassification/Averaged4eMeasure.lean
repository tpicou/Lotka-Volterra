import Maths.SixSpeciesClassification.Averaged4eGeometry
import Maths.SixSpeciesClassification.ProfileAUVWCoverage

/-! The support selection of a saturated invariant boundary measure is
compensated and, after excluding a single resident core, lies in a two-sided
graph. All rates and populations in this reduction use the original ODE. -/
namespace Maths.SixSpeciesClassification.Averaged4eMeasure
open Maths.Counterexample ProfileACompactFlow ProfileAFormalFaces ProfileAUVWMixtures
open Averaged4eRealization Averaged4eGeometry Set MeasureTheory Filter Topology
open InvariantPhysicalMeans (weight faceMean)
noncomputable section

def occupied (U : State) (μ : ProbabilityMeasure (CompactBoxFlow.Box U)) : Finset Mask :=
  Finset.univ.filter (fun s => 0 < weight μ (populations U) (cell s))

theorem occupied_iff (U : State) (μ : ProbabilityMeasure (CompactBoxFlow.Box U)) (s : Mask) :
    s ∈ occupied U μ ↔ 0 < weight μ (populations U) (cell s) := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

structure SelectionData (B : Interaction) (r : State) (a : Finset Mask) : Prop where
  nonempty : a.Nonempty
  physical : ∀ s ∈ a, ProfileACompensationRules.Physical B r s.val
  compensate : ∀ s ∈ a, ∀ i, 0 < formalRate B r (cell s) i →
    ∃ t ∈ a, formalRate B r (cell t) i < 0

theorem selection_data_of_principal {B : Interaction}
    (hP : PrincipalGrowth.PrincipalPositive 6 (-B)) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (sat : ∀ i, (∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0) :
    SelectionData B r (occupied U μ) := by
  classical
  obtain ⟨nonneg,total,phys,decomp⟩ := invariant_physical_decomposition B r U model μ inv
  let w := weight μ (populations U)
  have mean (S : Face) (hw : 0 < w S) :
      faceMean μ (populations U) S = formalFace B r S := by
    obtain ⟨res,abs⟩ := phys S hw
    exact formalFace_unique_of_principal B r hP
      S _ abs (fun i hi => (res i hi).2)
  have meanSat (i : Fin 6) : ∑ S, w S * formalRate B r S i ≤ 0 := by
    have le := sat i
    rw [decomp] at le
    convert le using 1
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : 0 < w S
    · rw [mean _ h]; rfl
    · have zero : w S = 0 := le_antisymm (le_of_not_gt h) (nonneg S)
      change w S * _ = w S * _
      rw [zero,zero_mul,zero_mul]
  constructor
  · by_contra! empty
    have n (S : Face) : w S ≤ 0 := by
      obtain ⟨s,rfl⟩ := cell.surjective S
      exact le_of_not_gt (fun h => (Finset.notMem_empty s) (empty ▸ (occupied_iff U μ s).mpr h))
    have h := Finset.sum_nonpos (s := Finset.univ) (fun S _ => n S)
    change (∑ S, w S) = 1 at total
    linarith
  · intro s hs i hi
    have h := (occupied_iff U μ s).mp hs
    have pos := ((phys _ h).1 i hi).1
    rwa [mean _ h] at pos
  · intro s hs i gain
    obtain ⟨T,ht,loss⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
      w _ nonneg (meanSat i) (cell s) ((occupied_iff U μ s).mp hs) gain
    obtain ⟨t,rfl⟩ := cell.surjective T
    exact ⟨t,(occupied_iff U μ t).mpr ht,loss⟩

theorem recurrent_graph_of_available {B : Interaction}
    (hP : PrincipalGrowth.PrincipalPositive 6 (-B)) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (sinks : ProfileAProperGraphCommon.FacetSinks B r)
    (hU : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
    (available : ∀ s, ProfileAAmbientResidentCores.Available B r U model s)
    (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _))
    (step : model.flow 1 '' (K : Set _) = (K : Set _))
    (boundary : ∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : MeasurePreserving (model.flow 1) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _))
    (Dμ : SelectionData B r (occupied U μ)) :
    ∃ active, ProfileAUVWCoverage.TwoSided B r active ∧ ∀ s ∈ occupied U μ, active s.val := by
  classical
  let D : ProfileAAmbientResidentCores.Data B r U model := fun s => Classical.choice
    (ProfileAAmbientResidentCores.exists_core_of_available B r U hU model s (available s))
  let patch := ProfileAAmbientConnections.Patch.of_data D available
  have recur (s : Mask) (hs : s ∈ occupied U μ) :=
    ProfileAUVWLocalization.recurrent_point_of_mass B r U model K
      (fun z hz => step ▸ mem_image_of_mem (model.flow 1) hz) μ inv carried (cell s)
      ((occupied_iff U μ s).mp hs)
  rcases ProfileAChainCoreDichotomy.single_or_two_sided B r U model D K K.isCompact step chain
    (by intro path whole start
        obtain ⟨s,t,past,future⟩ := ProfileABoundaryEndpoints.exists_endpoints_below
          B r U hP sinks model patch _ (fun s _ => available s) path whole (boundary _ start) (Nat.lt_succ_self _)
        exact ⟨s,t,past,future,ProfileAAmbientConnections.connection_of_patch
          B r U hP model patch path whole s t past future⟩) with ⟨t,only⟩ | ⟨active,bd,phys,next,prev,hit⟩
  · have same (s : Mask) (hs : s ∈ occupied U μ) : s = t := by
      obtain ⟨z,hz,supp,_⟩ := recur s hs
      have e := ProfileAStateSupport.index_face U z
      rw [ProfileAStateSupport.core_index D t (only hz),supp] at e
      exact (ProfileAStateSupport.maskFace_injective e).symm
    obtain ⟨s,hs⟩ := Dμ.nonempty
    obtain ⟨z,hz,supp,_⟩ := recur s hs
    obtain ⟨j,hj⟩ := boundary z hz
    have missing : j ∉ cell s := by
      rw [← supp,ProfileAStateSupport.mem_support,hj]
      exact lt_irrefl _
    have sub : cell s ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun eq => missing (eq ▸ Finset.mem_univ _)⟩
    have full : q = formalFace B r Finset.univ := formalFace_unique_of_principal B r
      hP _ _ (by simp) (fun i _ => heq i)
    obtain ⟨i,_,_,pos⟩ := ProfileAUVWBasis.invader_of_subset _ hP
      r _ _ sub (fun j _ => full ▸ hq j)
    obtain ⟨u,hu,loss⟩ := Dμ.compensate s hs i pos
    rw [(same u hu).trans (same s hs).symm] at loss
    exact False.elim ((not_lt_of_ge pos.le) loss)
  · refine ⟨active,⟨bd,phys,next,prev⟩,?_⟩
    intro s hs
    obtain ⟨z,hz,supp,returns⟩ := recur s hs
    have index : ProfileAStateSupport.index U z = s :=
      ProfileAStateSupport.maskFace_injective ((ProfileAStateSupport.index_face U z).trans supp)
    have eligible : ProfileAAmbientResidentCores.Eligible B r (ProfileAStateSupport.index U z) :=
      ⟨(ProfileAStateSupport.boundary_iff U z).mpr (boundary z hz),index ▸ Dμ.physical s hs⟩
    have inside := ProfileAUVWCoverage.recurrent_mem_core D z eligible returns
    exact hit s ⟨z,hz,index ▸ inside⟩

theorem recurrent_graph_of_principal {B : Interaction}
    (hP : PrincipalGrowth.PrincipalPositive 6 (-B)) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (conditions : ProfileAResidentPersistence.FaceConditions B r)
    (sinks : ProfileAProperGraphCommon.FacetSinks B r)
    (hU : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
    (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _))
    (step : model.flow 1 '' (K : Set _) = (K : Set _))
    (boundary : ∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : MeasurePreserving (model.flow 1) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _))
    (Dμ : SelectionData B r (occupied U μ)) :
    ∃ active, ProfileAUVWCoverage.TwoSided B r active ∧ ∀ s ∈ occupied U μ, active s.val :=
  recurrent_graph_of_available hP r q U hq heq sinks hU model
    (ProfileAAmbientResidentCores.available_of_conditions B r U conditions hU model)
    K chain step boundary μ inv carried Dμ

theorem selection_data {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (sat : ∀ i, (∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0) :
    SelectionData B r (occupied U μ) :=
  selection_data_of_principal (Averaged4ePrincipal.original_principal hB) r U model μ inv sat

theorem recurrent_graph {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (conditions : ProfileAResidentPersistence.FaceConditions B r)
    (sinks : ProfileAProperGraphCommon.FacetSinks B r)
    (hU : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
    (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _))
    (step : model.flow 1 '' (K : Set _) = (K : Set _))
    (boundary : ∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : MeasurePreserving (model.flow 1) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _))
    (Dμ : SelectionData B r (occupied U μ)) :
    ∃ active, ProfileAUVWCoverage.TwoSided B r active ∧ ∀ s ∈ occupied U μ, active s.val :=
  recurrent_graph_of_principal (Averaged4ePrincipal.original_principal hB) r q U hq heq conditions sinks hU model K chain step boundary μ inv carried Dμ

end
end Maths.SixSpeciesClassification.Averaged4eMeasure
