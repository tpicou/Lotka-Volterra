import Maths.SixSpeciesClassification.CertificatePermanence
import Maths.SixSpeciesClassification.OrderedPairPermanence

/-! The proof for 246 classes extended to two classes with overlapping
records. Membership only concerns the signs, up to relabeling. -/
namespace Maths.SixSpeciesClassification.VerifiedCohort
open Maths.Counterexample CondensedFacetTransport

def keys := CertificatePermanence.keys ++ OrderedPairCoverage.keys

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : keys.length = 248 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  decide +kernel

theorem distinct_orbits :
    keys.length = 248 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨checked.1,checked.2.1,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl
  exact CertificateOrbits.orbit_unique B k (checked.2.2 k hk) l (checked.2.2 l hl)

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,matching⟩ := member
  rcases List.mem_append.mp hk with h | h
  · exact CertificatePermanence.end_to_end A ⟨k,h,matching⟩
  · exact OrderedPairCoverage.end_to_end A ⟨k,h,matching⟩

/-- The six sign classes selected by the sampling study. The linear
programs and the choice of examples are independent of this proof. -/
def sampleKeys : List (Nat × Nat) :=
  [(0x5cc4b0220,0x548010200), (0x54c4b0620,0x548010200),
   (0x7a39a1104,0x3a2000004), (0x663918c20,0x440900400),
   (0x7638b0210,0x221020200), (0x7238b0210,0x221020200)]

theorem sample_checked : sampleKeys.length = 6 ∧ sampleKeys.Nodup ∧
    ∀ k ∈ sampleKeys, k ∈ keys := by decide +kernel

theorem sample_end_to_end (A : Interaction)
    (member : ∃ k ∈ sampleKeys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,matching⟩ := member
  exact end_to_end A ⟨k,sample_checked.2.2 k hk,matching⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``checked, ``distinct_orbits, ``end_to_end, ``sample_checked, ``sample_end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.VerifiedCohort
