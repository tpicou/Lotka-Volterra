import Maths.SixSpeciesClassification.Hybrid.Eleven1896ResidentLaw
import Maths.SixSpeciesClassification.Hybrid.Eleven1896Final

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioEleven1896Resident
open Maths.Counterexample

noncomputable section

/-- Unsaturated mean growth on every physically occupied subfamily of
the eleven specified masks, allowing arbitrary deletion of optional edges. -/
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
  obtain ⟨g,v,x,h⟩ := normalized diag fit principal hq eq w nn total physical support mean
  exact Eleven1896.excludes h.law

open Lean Elab Command in
run_cmd do
  for decl in #[``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioEleven1896Resident
