import Maths.SixSpeciesClassification.PentagonPermanence
import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.CondensedPermanence
import Maths.SixSpeciesClassification.GroupedPermanence
import Maths.SixSpeciesClassification.RingRowsPermanence
import Maths.SixSpeciesClassification.FourGainPermanence

/-! One permanence theorem for 246 members of the certificate cohort.
The other 434 entries of the cohort have no verdict from this theorem. -/
namespace Maths.SixSpeciesClassification.CertificatePermanence
open Maths.Counterexample CondensedFacetTransport

def keys : List (Nat × Nat) :=
  ((InitialCertificateRows.keys ++ RingRows.combined) ++ PentagonCoverage.keys) ++ FourGainCoverage.keys

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : keys.length = 246 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  decide +kernel

/-- One theorem covers all six blocks. The permutation matching a signed
key may depend on the input matrix. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,realized⟩ := member
  simp only [keys, RingRows.combined, GroupedRows.combined, List.mem_append] at hk
  rcases hk with ((old | ((condensed | grouped) | other)) | pentagon) | four
  · exact InitialCertificateRows.end_to_end A ⟨k,old,σ,realized⟩
  · exact condensed_qualitatively_permanent A ⟨k,condensed,σ,realized⟩
  · exact GroupedRows.end_to_end A ⟨k,grouped,σ,realized⟩
  · exact RingRows.end_to_end A ⟨k,other,σ,realized⟩
  · exact PentagonCoverage.end_to_end A ⟨k,pentagon,σ,realized⟩
  · exact FourGainCoverage.end_to_end A ⟨k,four,σ,realized⟩

/-- Every listed key is realizable. No sign class is counted twice. -/
theorem distinct_orbits :
    keys.length = 246 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨checked.1,checked.2.1,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl
  exact CertificateOrbits.orbit_unique B k (checked.2.2 k hk) l (checked.2.2 l hl)

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``InitialCertificateRows.checked, ``InitialCertificateRows.end_to_end,
      ``checked, ``distinct_orbits, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CertificatePermanence
