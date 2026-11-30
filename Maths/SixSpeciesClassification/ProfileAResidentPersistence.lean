import Maths.SixSpeciesClassification.ProfileAProperSubsystemWeights
import Maths.SixSpeciesClassification.RelativeFacePersistence

/-! Every physical proper resident face of the original Profile A system
is uniformly persistent inside the actual compact box flow. The finite
relative mixture exclusion is proved by the imported actual coefficient
certificate; no Escapes or positive-weight certificate is assumed here.
This is a resident-face theorem, not full-system permanence. -/

open Set Filter Topology

namespace Maths.SixSpeciesClassification.ProfileAResidentPersistence
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization
noncomputable section

theorem relative_escape (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (outer : Nat)
    (houterlo : 0 < outer) (houterhi : outer < 63)
    (houter : Physical B r outer) :
    RelativeFacePersistence.RelativeEscapes B r (maskFace outer) := by
  intro w hw hzero htotal
  obtain ⟨i,hi,hg⟩ := ProfileAProperSubsystemWeights.mixture_escape_all B r q
    hB hq heq outer houterlo houterhi houter w hw hzero htotal
  exact ⟨⟨i,hi⟩,hg⟩

/-- Algebraic inputs for constructing every nonempty proper resident
attractor in an actual compact box flow. -/
structure FaceConditions (B : Interaction) (r : State) : Prop where
  principal : PrincipalGrowth.PrincipalPositive 6 (-B)
  escape : ∀ outer : Nat, 0 < outer → outer < 63 → Physical B r outer →
    RelativeFacePersistence.RelativeEscapes B r (maskFace outer)

theorem canonical_conditions (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) : FaceConditions B r :=
  ⟨ProfileAPrincipalMinors.original_principal_positive B hB, relative_escape B r q hB hq heq⟩

/-- The coordinate lower bound is uniform over all relative-positive
starts on this face of the given actual model. -/
theorem resident_lower_bound (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (outer : Nat) (houterlo : 0 < outer) (houterhi : outer < 63)
    (houter : Physical B r outer) :
    ∃ d > (0:ℝ), ∀ z : CompactBoxFlow.Box U,
      (∀ i, i ∉ maskFace outer → z.val i = 0) →
      (∀ i ∈ maskFace outer, 0 < z.val i) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ maskFace outer, d ≤ (model.flow t z).val i := by
  have finite_nonempty : ∀ s : Fin 63, 0 < s.val → (maskFace s.val).Nonempty := by decide
  exact RelativeFacePersistence.box_face_persistence B r U model (maskFace outer)
    (finite_nonempty ⟨outer,houterhi⟩ houterlo) hB
    (relative_escape B r q hB hq heq outer houterlo houterhi houter)

end
end Maths.SixSpeciesClassification.ProfileAResidentPersistence
