import Maths.SixSpeciesClassification.Hybrid.PortfolioFirstBridge
import Maths.SixSpeciesClassification.Hybrid.PortfolioFirst

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFirstResident

open Maths.Counterexample

/-- Point 2028 admits no saturated mixture on the union of groups 1 through 4.
Unused faces and zero off-diagonal coefficients are allowed. -/
theorem not_saturated {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (0x7e51e2104,0x540140100) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (support : ∀ S, 0 < w S → S ∈ group) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨_,hn,⟨s⟩⟩ := system_of_law diag fit principal eq w nn total support mean
  exact PortfolioFirst.excludes s hn hq

open Lean Elab Command in
run_cmd do
  for decl in #[``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioFirstResident
