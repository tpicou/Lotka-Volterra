import Maths.SixSpeciesClassification.DissipativeBounds
import Maths.SixSpeciesClassification.ProfileARealization

/-! Actual uniform eventual upper bounds for every original profile A matrix.
The ranking constrains only positive arcs; the negative feedback cycles remain.
No positive-equilibrium assumption is needed for this upper-bound conclusion. -/
namespace Maths.SixSpeciesClassification.ProfileADissipative
open Filter
open ProfileACanonical ProfileARealization DissipativeBounds
noncomputable section

/-- In displayed labels the positive graph is ranked 5,2,1,0,4,3.
This vector is the same ranking in canonical labels. -/
def rank : Fin 6 → ℕ := ![2,4,0,5,1,3]

theorem positive_pattern_ranked : ∀ i j : Fin 6,
    canonicalPattern i j = 1 → rank j < rank i := by decide

theorem realization_positive_ranked (B : Interaction) (hB : RealizesCanonical B) :
    PositiveRanked B rank := by
  intro i j _ hp
  apply positive_pattern_ranked i j
  exact (realizesSign_exact _ _ (hB i j)).2.1.mp hp

/-- Every supplied positive solution of the original equations eventually
enters one bounded population box, common to all initial conditions. -/
theorem uniform_upper (B : Interaction) (r : State) (hB : RealizesCanonical B) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ → State, (∀ i, 0 < x 0 i) → Solution B r x →
      ∀ᶠ t in atTop, ∀ i, 0 < x t i ∧ x t i < M :=
  uniform_eventual_upper B r rank (realization_positive_ranked B hB)
    (diagonal_negative B hB)

end
end Maths.SixSpeciesClassification.ProfileADissipative
