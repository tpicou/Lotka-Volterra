import Maths.SixSpeciesClassification.FiniteGrowthSeparation
import Maths.SixSpeciesClassification.ProfileARealWeights

/-! The exact algebraic condition sufficient for the completed actual-flow
argument. This file makes the remaining universal mixture obligation explicit;
it does not assert that obligation unconditionally for Profile A. -/
namespace Maths.SixSpeciesClassification.ProfileAGlobalMixtures
open Maths.Counterexample ProfileAFormalFaces
open ProfileARealization (RealizesCanonical)
noncomputable section

def ProperPhysical (B : Interaction) (r : State) (S : Face) : Prop :=
  S ≠ Finset.univ ∧ ∀ i ∈ S, 0 < formalFace B r S i

/-- All physical proper faces are included, including the empty face.
Every weight may vanish; only a nonzero total mass is required. -/
def Escapes (B : Interaction) (r : State) : Prop :=
  ∀ w : Face → ℝ, (∀ S, 0 ≤ w S) →
    (∀ S, ¬ ProperPhysical B r S → w S = 0) → 0 < ∑ S, w S →
    ∃ i, 0 < ∑ S, w S * formalRate B r S i

theorem common_weights_of_escape (B : Interaction) (r : State) (escape : Escapes B r) :
    ∃ p : State, (∀ i, 0 < p i) ∧ ∀ S : Face, S ≠ Finset.univ →
      (∀ i ∈ S, 0 < formalFace B r S i) → 0 < ∑ i, p i * formalRate B r S i := by
  obtain ⟨p,hp,hg⟩ := FiniteGrowthSeparation.positive_weights_of_selected_mixtures
    (formalRate B r) (ProperPhysical B r) escape
  exact ⟨p,hp,fun S hS hx => hg S ⟨hS,hx⟩⟩

/-- No further dynamical hypotheses are needed after this finite algebraic
input. The global existence, absorbing flow and lower-bound proof are composed. -/
theorem permanent_of_escape (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (escape : Escapes B r) : Permanent B r := by
  obtain ⟨p,hp,hg⟩ := common_weights_of_escape B r escape
  exact ProfileARealWeights.profile_a_permanent_of_formal_weights B r p hB hp hg

end
end Maths.SixSpeciesClassification.ProfileAGlobalMixtures
