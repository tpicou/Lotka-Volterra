import Maths.SixSpeciesClassification.Hybrid.Opt1745Decode
import Maths.SixSpeciesClassification.Hybrid.Opt1745Finish

namespace Maths.SixSpeciesClassification.Hybrid.Portfolio1745Resident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate)

noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- For any compatible host matrix with a positive equilibrium, every
probability law on the eight faces, feasible on its positive support,
gives strictly positive mean growth for at least one species. -/
theorem positive_mean (pt : Point) {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (pointKey pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (mass : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → ∀ i ∈ S, 0 < formalFace B r S i)
    (support : ∀ S, 0 < w S → S ∈ pointGroup pt) :
    ∃ i, 0 < ∑ S, w S * formalRate B r S i := by
  by_contra h
  have mean (i : Species) : (∑ S, w S * formalRate B r S i) ≤ 0 :=
    not_lt.mp (fun hp => h ⟨i,hp⟩)
  obtain ⟨p,v,x,rev,t⟩ := normalized pt diag fit principal hq eq w nn mass physical support mean
  exact t.impossible rev

open Lean Elab Command in
run_cmd do
  for decl in #[``positive_mean] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Portfolio1745Resident
