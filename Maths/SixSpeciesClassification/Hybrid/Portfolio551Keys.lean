import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 551. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio551Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x5edda0810,0x125d00800)

def rows : List OptionalPilot.Row :=
  [⟨(0x5eb520420,0x63420000),0x5ed4a0810,0x125400800,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x5ead20420,0x62c20000),0x5e9ca0810,0x121c00800,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x2e6d10420,0xc2c10000),0x58dca0810,0x105c00800,![0,2,1,3,5,4],![0,2,1,3,5,4]⟩,
      ⟨(0x5cbd20420,0x43c20000),0x5cdca0810,0x105c00800,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x5ebd20420,0x63c20000),0x5edca0810,0x125c00800,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x5aa960420,0x22860000),0x4e99a0810,0x21900800,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x5e99a0810,0xa18a0000),0x5e99a0810,0x121900800,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x5ed9a0810,0x125900800),0x5ed9a0810,0x125900800,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x5ed5a0810,0x125500800),0x5ed5a0810,0x125500800,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3ed5a0220,0x12c180020),0x5cdda0810,0x105d00800,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x5edda0810,0x125d00800),0x5edda0810,0x125d00800,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3ebd08820,0x69900800),0x5e9da0810,0x121d00800,![2,1,0,4,3,5],![2,1,0,4,3,5]⟩,
      ⟨(0x6ced08410,0x640500400),0x4e9da0810,0x21d00800,![2,1,0,4,5,3],![2,1,0,5,3,4]⟩,
      ⟨(0x78e950408,0x704140400),0x58dda0810,0x105d00800,![0,1,2,4,5,3],![0,1,2,5,3,4]⟩,
      ⟨(0x6e6550810,0x4c0450000),0x4ed9a0810,0x25900800,![2,0,1,3,5,4],![1,2,0,3,5,4]⟩,
      ⟨(0x6ed988808,0x2e9008000),0x4edda0810,0x25d00800,![2,0,1,5,3,4],![1,2,0,4,5,3]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x5eb520420,0x63420000), (0x5ead20420,0x62c20000), (0x5ebd20420,0x63c20000),
      (0x5aa960420,0x22860000), (0x5e99a0810,0xa18a0000), (0x5ed9a0810,0x125900800),
      (0x5ed5a0810,0x125500800), (0x5edda0810,0x125d00800), (0x3ebd08820,0x69900800),
      (0x6ced08410,0x640500400), (0x6e6550810,0x4c0450000), (0x6ed988808,0x2e9008000)]

def extra : List Key :=
  [(0x2e6d10420,0xc2c10000), (0x5cbd20420,0x43c20000), (0x3ed5a0220,0x12c180020),
      (0x78e950408,0x704140400)]

theorem aligned :
    host = representative 551 ∧
    keys = [representative 240, representative 318, representative 319, representative 320,
      representative 321, representative 470, representative 471, representative 484,
      representative 543, representative 550, representative 551, representative 679,
      representative 750, representative 944, representative 1150, representative 1154] ∧
    cohort = [representative 240, representative 318, representative 321, representative 470,
      representative 471, representative 484, representative 543, representative 551,
      representative 679, representative 750, representative 1150, representative 1154] ∧
    extra = [representative 319, representative 320, representative 550, representative 944] := by decide +kernel

theorem checked : keys.length = 16 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 12 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 4 ∧ extra.Nodup ∧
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
    keys.length = 16 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio551Keys
