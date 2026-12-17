import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.ADFinish

/-! The two points with A to D, including simultaneous relabeling. -/
namespace Maths.SixSpeciesClassification.Hybrid.ADSection
open Maths.Counterexample CondensedFacetTransport
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

def additions : List (Nat × Nat) := [AD.Raw.key .p1442, AD.Raw.key .p1743]

theorem aligned : additions = [(0x346c18c28,0x240018400), (0x1ea4a8324,0x148000300)] ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys := by
  decide +kernel

theorem relabeled (pt : AD.Raw.Point) (A : Interaction)
    (member : ∃ σ, Realizes (AD.Raw.key pt).1 (AD.Raw.key pt).2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨σ,h⟩ := member
  exact InitialCertificateRows.transport (k := AD.Raw.key pt) h (by cases pt <;> decide +kernel)
    (AD.permanent pt (relabel σ A) h)

theorem additions_end_to_end (A : Interaction)
    (member : ∃ k ∈ additions, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,matching⟩ := member
  simp only [additions, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact relabeled .p1442 A matching
  · exact relabeled .p1743 A matching

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``relabeled, ``additions_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ADSection
