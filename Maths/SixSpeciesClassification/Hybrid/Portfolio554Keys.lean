import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 554. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio554Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x7e7590420,0x4c2490000)

def rows : List OptionalPilot.Row :=
  [⟨(0x5eb920420,0x122900020),0x767490420,0x442490000,![2,0,1,3,5,4],![1,2,0,3,5,4]⟩,
      ⟨(0x7a6450810,0x480450000),0x765490420,0x440490000,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x7e6450810,0x4c0450000),0x7e5490420,0x4c0490000,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x7e7510420,0x544500400),0x7e7490420,0x4c2490000,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x58d9a0810,0x818a0000),0x366590420,0x42490000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x58e960420,0x2860000),0x365590420,0x40490000,![1,0,2,3,5,4],![1,0,2,3,5,4]⟩,
      ⟨(0x5cd9a0810,0x818a0000),0x367590420,0x42490000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x5ed1a0810,0xa10a0000),0x767190420,0x442090000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x5ed9a0810,0xa18a0000),0x767590420,0x442490000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x5cf9a0810,0x838a0000),0x3e7590420,0xc2490000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x7e7190420,0x4c2090000),0x7e7190420,0x4c2090000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x7e7590420,0x4c2490000),0x7e7590420,0x4c2490000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3e6590420,0xc2490000),0x3e6590420,0xc2490000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3e6550810,0xc0450000),0x3e5590420,0xc0490000,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x7a6550810,0x480450000),0x765590420,0x440490000,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x7e6550810,0x4c0450000),0x7e5590420,0x4c0490000,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x5eb920420,0x122900020), (0x7e7510420,0x544500400), (0x5ed1a0810,0xa10a0000),
      (0x5ed9a0810,0xa18a0000), (0x7e7190420,0x4c2090000), (0x7e7590420,0x4c2490000),
      (0x7a6550810,0x480450000), (0x7e6550810,0x4c0450000)]

def extra : List Key :=
  [(0x7a6450810,0x480450000), (0x7e6450810,0x4c0450000), (0x58d9a0810,0x818a0000),
      (0x58e960420,0x2860000), (0x5cd9a0810,0x818a0000), (0x5cf9a0810,0x838a0000),
      (0x3e6590420,0xc2490000), (0x3e6550810,0xc0450000)]

theorem aligned :
    host = representative 554 ∧
    keys = [representative 124, representative 393, representative 394, representative 427,
      representative 474, representative 475, representative 476, representative 479,
      representative 483, representative 490, representative 542, representative 554,
      representative 1129, representative 1149, representative 1151, representative 1152] ∧
    cohort = [representative 124, representative 427, representative 479, representative 483,
      representative 542, representative 554, representative 1151, representative 1152] ∧
    extra = [representative 393, representative 394, representative 474, representative 475,
      representative 476, representative 490, representative 1129, representative 1149] := by decide +kernel

theorem checked : keys.length = 16 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 8 ∧ cohort.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio554Keys
