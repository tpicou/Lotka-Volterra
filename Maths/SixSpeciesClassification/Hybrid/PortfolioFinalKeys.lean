import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits
import Maths.SixSpeciesClassification.Hybrid.CohortRemainder678

-- shared38 section Portfolio1745Keys
-- shared38 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared38 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1745. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1745Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x1eacb0524,0x140400500)

def rows : List OptionalPilot.Row :=
  [⟨(0x366c18420,0x240018400),0x1ea430520,0x140400500,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
      ⟨(0x36a530620,0x140500400),0x1ea4b0520,0x140400500,![0,3,2,1,4,5],![0,3,2,1,4,5]⟩,
      ⟨(0x3a5c18a10,0x280018010),0x1ea430524,0x140400500,![3,0,1,2,4,5],![1,2,3,0,4,5]⟩,
      ⟨(0x366c18c28,0x240018400),0x1eac30524,0x140400500,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
      ⟨(0x362c18520,0x240018400),0x1e84b0520,0x140400500,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
      ⟨(0x1eac28320,0x148000300),0x1e8cb0520,0x140400500,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x366c18528,0x240018400),0x1ea4b0524,0x140400500,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
      ⟨(0x1eacb0524,0x140400500),0x1eacb0524,0x140400500,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x362c18528,0x240018400),0x1e84b0524,0x140400500,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
      ⟨(0x1eac28324,0x148000300),0x1e8cb0524,0x140400500,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x366c18c28,0x240018400), (0x1eacb0524,0x140400500)]

def extra : List Key :=
  [(0x366c18420,0x240018400), (0x36a530620,0x140500400), (0x3a5c18a10,0x280018010),
      (0x362c18520,0x240018400), (0x1eac28320,0x148000300), (0x366c18528,0x240018400),
      (0x362c18528,0x240018400), (0x1eac28324,0x148000300)]

theorem aligned :
    host = representative 1745 ∧
    keys = [representative 248, representative 827, representative 1432, representative 1444,
      representative 1621, representative 1622, representative 1733, representative 1745,
      representative 1969, representative 1970] ∧
    cohort = [representative 1444, representative 1745] ∧
    extra = [representative 248, representative 827, representative 1432, representative 1621,
      representative 1622, representative 1733, representative 1969, representative 1970] := by decide +kernel

theorem checked : keys.length = 10 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ CertificateOrbits.keys := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 2 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 8 ∧ extra.Nodup ∧
    ∀ k ∈ extra, k ∉ CertificateOrbits.keys := by decide +kernel

theorem assignments : rows.all (WeakInventory.checked host.1 host.2) = true := by
  decide +kernel

theorem cycles : GraphDecision.cycleAccepts (signed host.1 host.2) = true := by
  decide +kernel

theorem scores_distinct : (keys.map keyScore).Nodup := by decide +kernel

theorem orbit_unique (B : Interaction) (k : Key) (hk : k ∈ keys)
    (l : Key) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on checked.2).mp scores_distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem distinct_orbits :
    keys.length = 10 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

/-- Use the optional host theorem on the relabeled realization. -/
theorem resolved_of_required (supplied : WallInput.Required host) : Extra.Resolves keys := by
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have ok := List.all_eq_true.mp assignments w hw
  intro B signs
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true, decide_eq_true_eq,
    Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,alignedSigns⟩,sub⟩ := ok
  let σ : Equiv.Perm (Fin 6) := ⟨w.back,w.forward,right,left⟩
  apply (HKS.common_relabel_iff σ B).mp
  apply WallInput.of_subpattern (k := host) sub cycles supplied
  intro i j
  rw [alignedSigns i j]
  exact signs (w.back i) (w.back j)

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``checked, ``host_in, ``split_keys, ``cohort_in, ``extra_in, ``cohort_checked, ``extra_checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1745Keys

-- shared38 section SectionInventory680
-- shared38 dependency Maths.SixSpeciesClassification.Hybrid.CohortRemainder678
-- shared38 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1745Keys

/-! The final signed inventory equals the entire certificate list as a set.
Permanence for each part is supplied by its own section. -/
namespace Maths.SixSpeciesClassification.Hybrid.SectionInventory680
open Maths.Counterexample CondensedFacetTransport
open Coverage
open CertificateOrbits (keyScore score_of_realizes)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def batch : List (Nat × Nat) :=
  Portfolio1745Keys.keys

def additions : List (Nat × Nat) :=
  Portfolio1745Keys.cohort

def keys : List (Nat × Nat) := SectionInventory678.keys ++ additions

theorem batch_distinct :
    batch.length = 10 ∧ batch.Nodup ∧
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
    additions.length = 2 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ SectionInventory678.keys := by
  have apart : ∀ k ∈ additions, k ∉ SectionInventory678.keys := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro k hk
  refine ⟨?_,apart k hk⟩
  exact Portfolio1745Keys.cohort_checked.2.2 k hk

theorem complete : keys.toFinset = CertificateOrbits.keys.toFinset :=
  CohortRemainder678.inventory

theorem checked :
    keys.length = 680 ∧ keys.Nodup ∧ ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_,List.nodup_append.mpr ⟨SectionInventory678.checked.2.1,fresh.2.1,?_⟩,?_⟩
  · rw [List.length_append,SectionInventory678.checked.1,fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact SectionInventory678.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 680 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨checked.1,checked.2.1,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl
  exact CertificateOrbits.orbit_unique B k (checked.2.2 k hk) l (checked.2.2 l hl)

open Lean Elab Command in
run_cmd do
  for decl in #[``batch_distinct, ``fresh, ``complete, ``checked, ``distinct_orbits] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.SectionInventory680
