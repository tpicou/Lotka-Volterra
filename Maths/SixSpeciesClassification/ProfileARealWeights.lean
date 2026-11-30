import Maths.SixSpeciesClassification.FaceWeightedBoundary
import Maths.SixSpeciesClassification.ProfileAPermanenceCriterion
import Maths.SixSpeciesClassification.ProfileAFormalFaces

/-! Common real face weights imply permanence for the constructed original
profile A system. Existence of those algebraic weights is a separate theorem;
no invariant flow, eventual lower bound, or boundary block is assumed. -/

namespace Maths.SixSpeciesClassification.ProfileARealWeights
open Maths.Counterexample Set Filter Topology
open ProfileACompactFlow ProfileAPermanenceCriterion ResidentMeanBridge
open scoped BoundedContinuousFunction
noncomputable section

/-- Formal face uniqueness converts the finite algebraic weight certificate
into the physical-face interface consumed by invariant means. -/
theorem formal_weights_imply_face_weights (B : Interaction) (r p : State)
    (hB : ProfileARealization.RealizesCanonical B)
    (weights : ∀ S : Finset (Fin 6), S ≠ Finset.univ →
      (∀ i ∈ S, 0 < ProfileAFormalFaces.formalFace B r S i) →
      0 < ∑ i, p i * ProfileAFormalFaces.formalRate B r S i) :
    FaceWeightedBoundary.FaceWeights B r p := by
  intro S hS x hresident habsent
  have heq := ProfileAFormalFaces.formalFace_unique B r hB S x habsent
    (fun i hi => (hresident i hi).2)
  have h := weights S hS (fun i hi => heq ▸ (hresident i hi).1)
  simpa only [ProfileAFormalFaces.formalRate,← heq,
    PositiveEquilibriumNormalization.growth,affineGrowth] using h

/-- A common real face certificate supplies lower and upper bounds for
every original solution through the single actual absorbing compact flow. -/
theorem bounds_of_absorbing_face_weights (B : Interaction) (r U p : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) (absorbs : Absorbs B r U model)
    (hp : ∀ i, 0 < p i) (faces : FaceWeightedBoundary.FaceWeights B r p) :
    ∃ d > (0:ℝ), ∀ x : ℝ → State, (∀ i, 0 < x 0 i) → Solution B r x →
      ∀ᶠ t : ℝ in atTop, ∀ i, d ≤ x t i ∧ x t i ≤ U i := by
  obtain ⟨T,hT,hblock⟩ := FaceWeightedBoundary.exists_boundary_block B r p hp faces
    (populations U) model.flow model.continuous model.zero model.add
    (populations_nonnegative U)
    (by intro i x t ht; exact populations_ode B r U model i x t ht)
  obtain ⟨η,hη,hproduct⟩ := RealMonomialPersistence.persistence_of_boundary_block
    model.flow model.continuous model.zero model.add p hp (populations U) (rates B r U)
    (populations_nonnegative U)
    (by intro i x t ht; exact populations_ode B r U model i x t ht)
    hT hblock
  obtain ⟨d,hd,hcoords⟩ := RealMonomialPersistence.coordinates_of_value p hp (populations U)
    (populations_nonnegative U) hη
  refine ⟨d,hd,fun x hx hs => ?_⟩
  obtain ⟨entry,hentry,z,hz,hmatch⟩ := absorbs x hx hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hproduct z hz)
  refine eventually_atTop.mpr ⟨entry + max R 0,fun t ht i => ?_⟩
  have hs0 : 0 ≤ t-entry := by linarith [le_max_right R 0]
  have hsR : R ≤ t-entry := by linarith [le_max_left R 0]
  have heq := hmatch (t-entry) hs0
  rw [add_sub_cancel] at heq
  rw [heq]
  exact ⟨hcoords _ (hR _ hsR) i,(model.flow (t-entry) z).property.2 i⟩

/-- Actual algebraic face weights imply the literal original-coefficient
permanence definition. The compact flow and absorbing tail are constructed. -/
theorem profile_a_permanent_of_face_weights (B : Interaction) (r p : State)
    (hB : ProfileARealization.RealizesCanonical B)
    (hp : ∀ i, 0 < p i) (faces : FaceWeightedBoundary.FaceWeights B r p) :
    Permanent B r := by
  obtain ⟨U,hU,model,absorbs⟩ := exists_absorbing_model B r hB
  obtain ⟨d,hd,hbounds⟩ := bounds_of_absorbing_face_weights B r U p model absorbs hp faces
  let M := max 1 (Finset.univ.sup' Finset.univ_nonempty U)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hUM (i : Fin 6) : U i ≤ M :=
    (Finset.le_sup' U (Finset.mem_univ i)).trans (le_max_right _ _)
  let δ := min d (1/M)
  have hδ : 0 < δ := lt_min hd (div_pos zero_lt_one hM)
  have hδd : δ ≤ d := min_le_left _ _
  have hδM : δ*M ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right d (1/M)) hM.le
    simpa only [div_mul_cancel₀ _ hM.ne'] using h
  have hupper : M ≤ 1/δ := (le_div_iff₀ hδ).mpr (by nlinarith)
  refine ⟨δ,hδ,fun x hx hs i ε hε => ?_⟩
  filter_upwards [hbounds x hx hs] with t ht
  constructor
  · linarith [(ht i).1]
  · exact ((ht i).2.trans ((hUM i).trans hupper)).trans (by linarith)

/-- Finite formal-face weights are sufficient; all dynamics needed after
that algebraic input are proved by the preceding construction. -/
theorem profile_a_permanent_of_formal_weights (B : Interaction) (r p : State)
    (hB : ProfileARealization.RealizesCanonical B) (hp : ∀ i, 0 < p i)
    (weights : ∀ S : Finset (Fin 6), S ≠ Finset.univ →
      (∀ i ∈ S, 0 < ProfileAFormalFaces.formalFace B r S i) →
      0 < ∑ i, p i * ProfileAFormalFaces.formalRate B r S i) : Permanent B r :=
  profile_a_permanent_of_face_weights B r p hB hp
    (formal_weights_imply_face_weights B r p hB weights)

end
end Maths.SixSpeciesClassification.ProfileARealWeights
