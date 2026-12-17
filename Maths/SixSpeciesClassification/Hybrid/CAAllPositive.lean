import Maths.SixSpeciesClassification.Hybrid.CAAllDecode
import Maths.SixSpeciesClassification.Hybrid.CAAllFinish

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioCAResident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- On all nine masks for point 1832, any nonnegative probability law
with feasible positive support has some strictly positive mean growth. -/
theorem positive_mean {K : Interaction} {q r : State}
    (diag : ∀ i, K i i < 0) (fit : Fits key K)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-K))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita K r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (mass : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → ∀ i ∈ S, 0 < formalFace K r S i)
    (support : ∀ S, 0 < w S → S ∈ group) :
    ∃ i, 0 < ∑ S, w S * formalRate K r S i := by
  obtain ⟨p,v,x,h,sums⟩ := normalized diag fit principal hq eq w nn mass physical support
  obtain ⟨i,g⟩ := CAAll.positive_mean h
  rw [sums] at g
  exact ⟨label i,(div_pos_iff_of_pos_right (show 0 < speed K (label i) from
    neg_pos.mpr (diag (label i)))).mp g⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``positive_mean] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioCAResident
