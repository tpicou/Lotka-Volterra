import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1340. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1340Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x5eac72420,0x62c60000)

def rows : List OptionalPilot.Row :=
  [⟨(0x6e6cb0420,0x62830000),0x5eac32420,0x62c20000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x6e68a1420,0x62821000),0x5ea862420,0x62860000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x5aac62420,0x22c60000),0x5aac62420,0x22c60000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x5eac62420,0x62c60000),0x5eac62420,0x62c60000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x666ca1420,0x62821000),0x56a872420,0x62860000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x6e6ca1420,0x62821000),0x5ea872420,0x62860000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x56ac72420,0x62c60000),0x56ac72420,0x62c60000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x5eac72420,0x62c60000),0x5eac72420,0x62c60000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x5aacb1810,0x480431000),0x5aac72420,0x22c60000,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x6e6cb0420,0x62830000), (0x6e68a1420,0x62821000), (0x5aac62420,0x22c60000),
      (0x5eac62420,0x62c60000), (0x666ca1420,0x62821000), (0x6e6ca1420,0x62821000),
      (0x56ac72420,0x62c60000), (0x5eac72420,0x62c60000), (0x5aacb1810,0x480431000)]

def extra : List Key :=
  []

theorem aligned :
    host = representative 1340 ∧
    keys = [representative 423, representative 1214, representative 1234, representative 1235,
      representative 1287, representative 1288, representative 1339, representative 1340,
      representative 1351] ∧
    cohort = [representative 423, representative 1214, representative 1234, representative 1235,
      representative 1287, representative 1288, representative 1339, representative 1340,
      representative 1351] ∧
    extra = [] := by decide +kernel

theorem checked : keys.length = 9 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 9 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 0 ∧ extra.Nodup ∧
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
    keys.length = 9 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1340Keys
