import Maths.SixSpeciesClassification.Hybrid.SectionInventory
import Maths.SixSpeciesClassification.Hybrid.Portfolio1896Keys
import Maths.SixSpeciesClassification.Hybrid.Portfolio1844Keys

/-! A membership and distinctness theorem only. No permanence conclusion
for the earlier 425 entries is needed here. -/
namespace Maths.SixSpeciesClassification.Hybrid.SectionInventory551
open Maths.Counterexample CondensedFacetTransport
open Coverage
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def additions : List (Nat × Nat) := Portfolio1896Keys.cohort ++ Portfolio1844Keys.cohort
def keys : List (Nat × Nat) := SectionInventory.keys ++ additions

theorem fresh :
    additions.length = 126 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ SectionInventory.keys := by
  have apart : ∀ k ∈ additions, k ∉ SectionInventory.keys := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro k hk
  refine ⟨?_,apart k hk⟩
  exact (List.mem_append.mp hk).elim
    (Portfolio1896Keys.cohort_checked.2.2 k) (Portfolio1844Keys.cohort_checked.2.2 k)

theorem checked :
    keys.length = 551 ∧ keys.Nodup ∧ ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_,List.nodup_append.mpr ⟨SectionInventory.checked.2.1,fresh.2.1,?_⟩,?_⟩
  · rw [List.length_append,SectionInventory.checked.1,fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact SectionInventory.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 551 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨checked.1,checked.2.1,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl
  exact CertificateOrbits.orbit_unique B k (checked.2.2 k hk) l (checked.2.2 l hl)

open Lean Elab Command in
run_cmd do
  for decl in #[``fresh, ``checked, ``distinct_orbits] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.SectionInventory551
