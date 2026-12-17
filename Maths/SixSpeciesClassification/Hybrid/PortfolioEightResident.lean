import Maths.SixSpeciesClassification.Hybrid.EightDecode
import Maths.SixSpeciesClassification.Hybrid.EightExclude

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioEightResident
open Maths.Counterexample
noncomputable section

/-- Exclude a saturated mixture on any subfamily of the eight formal
faces at each point, allowing arbitrary deletions of optional entries. -/
theorem not_saturated (pt : Point) {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (support : ∀ S, 0 < w S → S ∈ group pt) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 :=
  not_saturated_of_excludes Eight.excludes pt diag fit principal equilibrium w nn total support

open Lean Elab Command in
run_cmd do
  for decl in #[``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioEightResident
