import Maths.SixSpeciesClassification.Averaged4eRealization
import Maths.SixSpeciesClassification.ProfileAChainCriterion
import Maths.SixSpeciesClassification.ProfileARowCertificates

/-! The averaged exclusion applied to the support cells of an invariant measure
for the original six-species flow. -/
namespace Maths.SixSpeciesClassification.Averaged4eRealization
open Maths.Counterexample MeasureTheory Set ProfileACompactFlow
open InvariantPhysicalMeans (weight faceMean)
open ProfileARowCertificates (maskFace)
noncomputable section

def family (extra : ℕ) : Finset (Finset (Fin 6)) :=
  {maskFace 37, maskFace 39, maskFace extra, maskFace 43, maskFace 58,
   maskFace 28, maskFace 29, maskFace 60}

/-- The two middle faces carry positive mass, and both endpoint pools carry
positive total mass. Alternatives of mass zero need no physicality hypothesis. -/
structure SelectedCells (U : State) (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (extra : ℕ) : Prop where
  branch : extra = 45 ∨ extra = 53
  outside : ∀ S ∉ family extra, weight μ (populations U) S = 0
  source : 0 < weight μ (populations U) (maskFace 37) +
    weight μ (populations U) (maskFace 39) + weight μ (populations U) (maskFace extra)
  terminal : 0 < weight μ (populations U) (maskFace 28) +
    weight μ (populations U) (maskFace 29) + weight μ (populations U) (maskFace 60)
  middle43 : 0 < weight μ (populations U) (maskFace 43)
  middle58 : 0 < weight μ (populations U) (maskFace 58)

private theorem sum_cells (extra : ℕ) (branch : extra = 45 ∨ extra = 53)
    (f : Finset (Fin 6) → ℝ) :
    ∑ S ∈ family extra, f S =
      ([37,39,extra,43,58,28,29,60].map (fun s => f (maskFace s))).sum := by
  rcases branch with rfl | rfl <;>
    simp (disch := decide) only [family,Finset.sum_insert,Finset.sum_singleton,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem selected_integral_positive {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (extra : ℕ) (cells : SelectedCells U μ extra) :
    ∃ i, 0 < ∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U)) := by
  obtain ⟨nonneg,_,phys,decomp⟩ := invariant_physical_decomposition B r U model μ inv
  let x := fun s => faceMean μ (populations U) (maskFace s)
  let w := fun s => weight μ (populations U) (maskFace s)
  have feasible (s : ℕ) (hs : 0 < w s) : ProfileARealization.FacePhysical B r s (x s) := by
    obtain ⟨resident,absent⟩ := phys (maskFace s) hs
    have mem (i : Fin 6) : i ∈ maskFace s ↔ ProfileACanonical.present s i := by simp [maskFace]
    exact ⟨fun i hi => absent i (fun h => hi ((mem i).mp h)),
      fun i hi => (resident i ((mem i).mpr hi)).1, fun i hi => (resident i ((mem i).mpr hi)).2⟩
  obtain ⟨i,positive⟩ := selected_positive_growth hB r q hq heq extra cells.branch x w
    (fun _ => nonneg _) cells.source cells.terminal cells.middle43 cells.middle58
    (fun s _ => feasible s)
  refine ⟨i,?_⟩
  rw [decomp, ← Finset.sum_subset (Finset.subset_univ (family extra)) (by
    intro S _ outside
    rw [cells.outside S outside,zero_mul]), sum_cells extra cells.branch]
  exact positive

/-- Sign-class permanence follows if each saturated boundary-chain measure has
one of the two occupied-support shapes. The implication constructs persistence
bounds for all positive trajectories from that placement condition. -/
theorem permanent_of_cell_coverage {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (place : ∀ (U : State) (_ : ∀ i, 0 < U i)
      (model : CompactBoxFlow.Model (vectorField B r) U)
      (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U)),
      CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _) →
      model.flow 1 '' (K : Set _) = (K : Set _) →
      (∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0) →
      ∀ μ : ProbabilityMeasure (CompactBoxFlow.Box U),
      (∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ) →
      (∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _)) →
      (∀ i, (∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0) →
      ∃ extra, SelectedCells U μ extra) : Permanent B r := by
  apply ProfileAChainCriterion.ranked_permanent_of_chain_conditions B r rank
    (positively_ranked hB) (diagonal_negative hB)
  intro U hU model K chain fixed boundary μ inv carried saturated
  obtain ⟨extra,cells⟩ := place U hU model K chain fixed
    (fun z hz => (ProfileAChainCriterion.value_eq_zero_iff U z).mp (boundary hz)) μ inv carried saturated
  obtain ⟨i,pos⟩ := selected_integral_positive hB r q U hq heq model μ
    (fun t ht => inv t ht.1) extra cells
  exact (not_lt_of_ge (saturated i)) pos

end
end Maths.SixSpeciesClassification.Averaged4eRealization
