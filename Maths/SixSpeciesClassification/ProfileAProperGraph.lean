import Maths.SixSpeciesClassification.ProfileAProperGraphFacet0
import Maths.SixSpeciesClassification.ProfileAProperGraphFacet1
import Maths.SixSpeciesClassification.ProfileAProperGraphFacet2
import Maths.SixSpeciesClassification.ProfileAProperGraphFacet3
import Maths.SixSpeciesClassification.ProfileAProperGraphFacet4
import Maths.SixSpeciesClassification.ProfileAProperGraphFacet5

/-! Acyclicity of the actual weak invasion graph inside every proper face.
This module does not assert that a dynamical connection or invariant component
is represented by an edge of the graph. -/
namespace Maths.SixSpeciesClassification.ProfileAProperGraph
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization ProfileAProperGraphCommon
noncomputable section

theorem no_closed_set (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (omitted : Fin 6) (active : Nat → Prop)
    (hbounded : ∀ s, active s → s < 64)
    (hfacet : ∀ s, active s → ¬ ProfileACanonical.present s omitted)
    (hnonempty : ∃ s, active s)
    (hphysical : ∀ s, active s → Physical B r s)
    (hnext : ∀ s, active s → ∃ t, active t ∧ WeakEdge B r s t) : False := by
  fin_cases omitted
  · exact ProfileAProperGraphFacet0.no_closed_set B r q hB hq heq active
      hbounded hfacet hnonempty hphysical hnext
  · exact ProfileAProperGraphFacet1.no_closed_set B r q hB hq heq active
      hbounded hfacet hnonempty hphysical hnext
  · exact ProfileAProperGraphFacet2.no_closed_set B r q hB hq heq active
      hbounded hfacet hnonempty hphysical hnext
  · exact ProfileAProperGraphFacet3.no_closed_set B r q hB hq heq active
      hbounded hfacet hnonempty hphysical hnext
  · exact ProfileAProperGraphFacet4.no_closed_set B r q hB hq heq active
      hbounded hfacet hnonempty hphysical hnext
  · exact ProfileAProperGraphFacet5.no_closed_set B r q hB hq heq active
      hbounded hfacet hnonempty hphysical hnext

theorem exists_sink (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (omitted : Fin 6) (active : Nat → Prop)
    (hbounded : ∀ s, active s → s < 64)
    (hfacet : ∀ s, active s → ¬ ProfileACanonical.present s omitted)
    (hnonempty : ∃ s, active s)
    (hphysical : ∀ s, active s → Physical B r s) :
    ∃ s, active s ∧ ∀ t, active t → ¬ WeakEdge B r s t := by
  classical
  by_contra! h
  apply no_closed_set B r q hB hq heq omitted active hbounded hfacet hnonempty hphysical
  intro s hs
  exact h s hs

theorem no_cycle (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (omitted : Fin 6) (n : Nat)
    (vertex : Fin (n + 1) → Fin 64)
    (hfacet : ∀ k, ¬ ProfileACanonical.present (vertex k) omitted)
    (hphysical : ∀ k, Physical B r (vertex k))
    (hedge : ∀ k, WeakEdge B r (vertex k) (vertex (k + 1))) : False := by
  let active : Nat → Prop := fun s => ∃ k, (vertex k).val = s
  apply no_closed_set B r q hB hq heq omitted active
  · rintro s ⟨k, rfl⟩
    exact (vertex k).isLt
  · rintro s ⟨k, rfl⟩
    exact hfacet k
  · exact ⟨vertex 0, 0, rfl⟩
  · rintro s ⟨k, rfl⟩
    exact hphysical k
  · rintro s ⟨k, rfl⟩
    exact ⟨vertex (k + 1), ⟨k + 1, rfl⟩, hedge k⟩

end
end Maths.SixSpeciesClassification.ProfileAProperGraph
