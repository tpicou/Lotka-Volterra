import Maths.SixSpeciesClassification.ProfileAResidentFlowAttractor
import Maths.SixSpeciesClassification.CompactTrappingMaximality

/-! The constructed resident hull is the maximal compact uniformly
resident invariant set. In fact it equals the sampled nested-image set. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.ProfileAResidentMaximal
open ProfileARealization ProfileAFormalFaces PositiveEquilibriumNormalization
noncomputable section

theorem subset_sampled (U : State) (S : Face)
    (F : ℝ → ClosedFaceFlow.Space U S → ClosedFaceFlow.Space U S)
    (D : ProfileAResidentFlowAttractor.Data U S F)
    (hF : Continuous (F D.sampled.step))
    (A : Set (ClosedFaceFlow.Space U S)) (hA : IsCompact A)
    (positive : ∀ z ∈ A, ∀ i ∈ S, 0 < z.val.val i)
    (invariant : F D.sampled.step '' A = A) : A ⊆ D.sampled.residentSet := by
  rw [D.sampled.residentSet_eq]
  apply CompactTrappingMaximality.invariant_subset (F D.sampled.step) hF
    D.sampled.strict_trapping hA invariant
  intro z hz
  obtain ⟨N,hN⟩ := D.sampled.enters_core z (positive z hz)
  exact ⟨N,hN N le_rfl⟩

theorem hull_eq_sampled (U : State) (S : Face)
    (F : ℝ → ClosedFaceFlow.Space U S → ClosedFaceFlow.Space U S)
    (D : ProfileAResidentFlowAttractor.Data U S F)
    (hF : Continuous (F D.sampled.step)) (h0 : ∀ z, F 0 z = z) :
    D.residentSet = D.sampled.residentSet := by
  apply Set.Subset.antisymm
  · exact subset_sampled U S F D hF D.residentSet D.compact_residentSet
      (fun z hz i hi => D.floor_pos.trans_le (D.lower z hz i hi))
      (D.invariant D.sampled.step D.sampled.step_pos.le)
  · intro z hz
    rw [D.hull_eq]
    exact ⟨0,⟨le_rfl,D.sampled.step_pos.le⟩,z,hz,h0 z⟩

theorem maximal (U : State) (S : Face)
    (F : ℝ → ClosedFaceFlow.Space U S → ClosedFaceFlow.Space U S)
    (D : ProfileAResidentFlowAttractor.Data U S F)
    (hF : Continuous (F D.sampled.step)) (h0 : ∀ z, F 0 z = z)
    (A : Set (ClosedFaceFlow.Space U S)) (hA : IsCompact A)
    (positive : ∀ z ∈ A, ∀ i ∈ S, 0 < z.val.val i)
    (invariant : F D.sampled.step '' A = A) : A ⊆ D.residentSet := by
  rw [hull_eq_sampled U S F D hF h0]
  exact subset_sampled U S F D hF A hA positive invariant

end
end Maths.SixSpeciesClassification.ProfileAResidentMaximal
