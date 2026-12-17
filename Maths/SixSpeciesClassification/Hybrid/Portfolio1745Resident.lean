import Maths.SixSpeciesClassification.Hybrid.Opt1745Positive
import Maths.SixSpeciesClassification.Hybrid.WallOptional

namespace Maths.SixSpeciesClassification.Hybrid.Portfolio1745Resident
open Maths.Counterexample
noncomputable section

def key : ℕ × ℕ := pointKey .p1745

def group : Finset Face := pointGroup .p1745

theorem signAt_eq : signAt = CondensedFacetRules.pattern := rfl

theorem fits_eq : Fits = WallOptional.Fits := rfl

/-- The eight prescribed faces cannot carry a saturated probability law.
Only positive-weight faces need to be feasible. -/
theorem not_saturated {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → feasible B r S)
    (support : ∀ S, 0 < w S → S ∈ group) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨i,hi⟩ := positive_mean .p1745 diag fit principal hq eq w nn total physical support
  exact (mean i).not_gt hi

open Lean Elab Command in
run_cmd do
  for decl in #[``signAt_eq, ``fits_eq, ``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Portfolio1745Resident
