import Maths.SixSpeciesClassification.Hybrid.SectionInventory565
import Maths.SixSpeciesClassification.Hybrid.Portfolio551Keys
import Maths.SixSpeciesClassification.Hybrid.Portfolio554Keys
import Maths.SixSpeciesClassification.Hybrid.Portfolio1340Keys
import Maths.SixSpeciesClassification.Hybrid.Portfolio1726Keys
import Maths.SixSpeciesClassification.Hybrid.Portfolio751Keys

/-! Distinctness and membership only. Each of the five separate section
theorems supplies its own dynamical conclusion. -/
namespace Maths.SixSpeciesClassification.Hybrid.SectionInventory600
open Maths.Counterexample CondensedFacetTransport
open Coverage
open CertificateOrbits (keyScore score_of_realizes)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def batch : List (Nat × Nat) :=
  Portfolio551Keys.keys ++
  (Portfolio554Keys.keys ++
  (Portfolio1340Keys.keys ++
  (Portfolio1726Keys.keys ++
  (Portfolio751Keys.keys))))

def additions : List (Nat × Nat) :=
  Portfolio551Keys.cohort ++
  (Portfolio554Keys.cohort ++
  (Portfolio1340Keys.cohort ++
  (Portfolio1726Keys.cohort ++
  (Portfolio751Keys.cohort))))

def keys : List (Nat × Nat) := SectionInventory565.keys ++ additions

theorem batch_distinct :
    batch.length = 60 ∧ batch.Nodup ∧
    (∀ k ∈ batch, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ batch → ∀ l ∈ batch,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  have nodup : batch.Nodup := by decide +kernel
  have scores : (batch.map keyScore).Nodup := by decide +kernel
  refine ⟨by decide +kernel,nodup,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl a b
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on nodup).mp scores k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem fresh :
    additions.length = 35 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ SectionInventory565.keys := by
  have apart : ∀ k ∈ additions, k ∉ SectionInventory565.keys := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro k hk
  refine ⟨?_,apart k hk⟩
  simp only [additions,List.mem_append] at hk
  rcases hk with a | (a | (a | (a | a)))
  · exact Portfolio551Keys.cohort_checked.2.2 k a
  · exact Portfolio554Keys.cohort_checked.2.2 k a
  · exact Portfolio1340Keys.cohort_checked.2.2 k a
  · exact Portfolio1726Keys.cohort_checked.2.2 k a
  · exact Portfolio751Keys.cohort_checked.2.2 k a

theorem checked :
    keys.length = 600 ∧ keys.Nodup ∧ ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_,List.nodup_append.mpr ⟨SectionInventory565.checked.2.1,fresh.2.1,?_⟩,?_⟩
  · rw [List.length_append,SectionInventory565.checked.1,fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact SectionInventory565.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 600 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨checked.1,checked.2.1,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl
  exact CertificateOrbits.orbit_unique B k (checked.2.2 k hk) l (checked.2.2 l hl)

open Lean Elab Command in
run_cmd do
  for decl in #[``batch_distinct, ``fresh, ``checked, ``distinct_orbits] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.SectionInventory600
