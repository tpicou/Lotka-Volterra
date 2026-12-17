import Maths.SixSpeciesClassification.CondensedRingProduct
import Maths.SixSpeciesClassification.CondensedFacetTransport

/-! A ring comparison remains valid after setting any subset of the
template variables to zero. The inverse estimate still requires positivity
of the principal minors of the actual matrix. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open CondensedFacetRules (pattern)
noncomputable section

/-- The template describes the interactions. The argument A is their
negative, so a negative interaction has a nonnegative entry here. -/
def WeakSigns (arcs neg : Nat) (A : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ i j, (pattern arcs neg i j = 2 → 0 ≤ A i j) ∧
    (pattern arcs neg i j = 1 → A i j ≤ 0) ∧
    (pattern arcs neg i j = 0 → A i j = 0)

end
end Maths.SixSpeciesClassification.CondensedReturns
