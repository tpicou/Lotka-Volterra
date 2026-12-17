import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1726. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1726Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x665cb1620,0x440c90000)

def rows : List OptionalPilot.Row :=
  [⟨(0x662918c20,0x440900400),0x6648b0620,0x440890000,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x4e9928c10,0x21900800),0x6654b0620,0x440490000,![0,2,1,3,5,4],![0,2,1,3,5,4]⟩,
      ⟨(0x4ead28420,0x22d00020),0x665c90620,0x440c90000,![2,0,1,3,5,4],![1,2,0,3,5,4]⟩,
      ⟨(0x663d18c20,0x440d00400),0x665cb0620,0x440c90000,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x662518c20,0x440500400),0x6644b0620,0x440490000,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x66c898220,0x26c000200),0x664c90620,0x440c90000,![0,2,1,4,3,5],![0,2,1,4,3,5]⟩,
      ⟨(0x4e9d28850,0x21d00800),0x665c91620,0x440c90000,![0,2,1,3,5,4],![0,2,1,3,5,4]⟩,
      ⟨(0x4e9928850,0x21900800),0x665491620,0x440490000,![0,2,1,3,5,4],![0,2,1,3,5,4]⟩,
      ⟨(0x665c62910,0x21822000),0x6654b1620,0x440490000,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩,
      ⟨(0x665cb1620,0x440c90000),0x665cb1620,0x440c90000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x662518460,0x440500400),0x664491620,0x440490000,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x369c0a320,0x24800a000),0x6644b1620,0x440490000,![0,1,3,4,2,5],![0,1,4,2,3,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x4ead28420,0x22d00020), (0x663d18c20,0x440d00400), (0x4e9d28850,0x21d00800),
      (0x665cb1620,0x440c90000)]

def extra : List Key :=
  [(0x662918c20,0x440900400), (0x4e9928c10,0x21900800), (0x662518c20,0x440500400),
      (0x66c898220,0x26c000200), (0x4e9928850,0x21900800), (0x665c62910,0x21822000),
      (0x662518460,0x440500400), (0x369c0a320,0x24800a000)]

theorem aligned :
    host = representative 1726 ∧
    keys = [representative 594, representative 674, representative 710, representative 752,
      representative 1065, representative 1070, representative 1106, representative 1670,
      representative 1698, representative 1726, representative 1834, representative 1836] ∧
    cohort = [representative 710, representative 752, representative 1106, representative 1726] ∧
    extra = [representative 594, representative 674, representative 1065, representative 1070,
      representative 1670, representative 1698, representative 1834, representative 1836] := by decide +kernel

theorem checked : keys.length = 12 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 4 ∧ cohort.Nodup ∧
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
    keys.length = 12 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1726Keys
