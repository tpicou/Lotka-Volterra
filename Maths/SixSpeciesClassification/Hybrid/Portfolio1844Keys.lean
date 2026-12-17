import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1844. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1844Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x3ee8f2220,0x648e0000)

def rows : List OptionalPilot.Row :=
  [⟨(0x762908420,0x60900400),0x3c48b0220,0x448a0000,![0,4,1,3,2,5],![0,2,4,3,1,5]⟩,
      ⟨(0x662928420,0x62828000),0x3648b0220,0x648a0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e2928420,0x62828000),0x3e48b0220,0x648a0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x7258a0210,0x125800200),0x3448f0220,0x448e0000,![1,4,0,2,3,5],![2,0,3,4,1,5]⟩,
      ⟨(0x7a6850808,0xa6800008),0x3c48f0220,0x448e0000,![4,0,1,2,3,5],![1,2,3,4,0,5]⟩,
      ⟨(0x6a3928810,0xa3828000),0x3648f0220,0x648e0000,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x6e3928420,0x63828000),0x3e48f0220,0x648e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x66290a420,0x62808000),0x3468b0220,0x448a0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e290a420,0x62808000),0x3c68b0220,0x448a0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x662918420,0x62808000),0x34c8b0220,0x448a0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e2918420,0x62808000),0x3cc8b0220,0x448a0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x666908420,0x60900400),0x3448b2220,0x448a0000,![0,4,1,3,2,5],![0,2,4,3,1,5]⟩,
      ⟨(0x766908420,0x60900400),0x3c48b2220,0x448a0000,![0,4,1,3,2,5],![0,2,4,3,1,5]⟩,
      ⟨(0x3668b0220,0x648a0000),0x3668b0220,0x648a0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3e68b0220,0x648a0000),0x3e68b0220,0x648a0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x6668b0220,0x608b0000),0x3648b2220,0x648a0000,![0,1,4,3,2,5],![0,1,4,3,2,5]⟩,
      ⟨(0x6e68b0220,0x608b0000),0x3e48b2220,0x648a0000,![0,1,4,3,2,5],![0,1,4,3,2,5]⟩,
      ⟨(0x36c8b0220,0x648a0000),0x36c8b0220,0x648a0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3ec8b0220,0x648a0000),0x3ec8b0220,0x648a0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x34e8b0220,0x448a0000),0x34e8b0220,0x448a0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3ce8b0220,0x448a0000),0x3ce8b0220,0x448a0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3ee8b0220,0x648a0000),0x3ee8b0220,0x648a0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x6a3918810,0xa3808000),0x34c8f0220,0x448e0000,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x6e3918420,0x63808000),0x3cc8f0220,0x448e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x5a3d28810,0xa3920000),0x36c8f0220,0x648e0000,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x5e3d28420,0x63920000),0x3ec8f0220,0x648e0000,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x78d4b0210,0x501490000),0x36e8b0220,0x648a0000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x66390a420,0x63808000),0x3468f0220,0x448e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e390a420,0x63808000),0x3c68f0220,0x448e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6a5988810,0xa0980010),0x3448f2220,0x448e0000,![4,0,1,3,2,5],![1,2,4,3,0,5]⟩,
      ⟨(0x7a5988810,0xa0980010),0x3c48f2220,0x448e0000,![4,0,1,3,2,5],![1,2,4,3,0,5]⟩,
      ⟨(0x5639a8420,0x63920000),0x3668f0220,0x648e0000,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x5e39a8420,0x63920000),0x3e68f0220,0x648e0000,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x6639a8420,0x63828000),0x3648f2220,0x648e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e39a8420,0x63828000),0x3e48f2220,0x648e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x5635a8420,0x63120000),0x34e8f0220,0x448e0000,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x5e35a8420,0x63120000),0x3ce8f0220,0x448e0000,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x3ee8f0220,0x648e0000),0x3ee8f0220,0x648e0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x663998420,0x63808000),0x34c8f2220,0x448e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e3998420,0x63808000),0x3cc8f2220,0x448e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6639b8420,0x63828000),0x36c8f2220,0x648e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e39b8420,0x63828000),0x3ec8f2220,0x648e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x74e4f0408,0x5024d0000),0x36e8f0220,0x648e0000,![1,0,2,3,5,4],![1,0,2,3,5,4]⟩,
      ⟨(0x666898220,0x60890000),0x34c8b2220,0x448a0000,![0,1,4,3,2,5],![0,1,4,3,2,5]⟩,
      ⟨(0x6e6898220,0x60890000),0x3cc8b2220,0x448a0000,![0,1,4,3,2,5],![0,1,4,3,2,5]⟩,
      ⟨(0x56ad22120,0x60c22000),0x36c8b2220,0x648a0000,![0,1,3,4,2,5],![0,1,4,2,3,5]⟩,
      ⟨(0x5ead22120,0x60c22000),0x3ec8b2220,0x648a0000,![0,1,3,4,2,5],![0,1,4,2,3,5]⟩,
      ⟨(0x666892220,0x60890000),0x3468b2220,0x448a0000,![0,1,4,3,2,5],![0,1,4,3,2,5]⟩,
      ⟨(0x6e6892220,0x60890000),0x3c68b2220,0x448a0000,![0,1,4,3,2,5],![0,1,4,3,2,5]⟩,
      ⟨(0x56aca2120,0x60c22000),0x3668b2220,0x648a0000,![0,1,3,4,2,5],![0,1,4,2,3,5]⟩,
      ⟨(0x5eaca2120,0x60c22000),0x3e68b2220,0x648a0000,![0,1,3,4,2,5],![0,1,4,2,3,5]⟩,
      ⟨(0x56a5a2120,0x60422000),0x34e8b2220,0x448a0000,![0,1,3,4,2,5],![0,1,4,2,3,5]⟩,
      ⟨(0x5ea5a2120,0x60422000),0x3ce8b2220,0x448a0000,![0,1,3,4,2,5],![0,1,4,2,3,5]⟩,
      ⟨(0x3eeca2120,0x68822000),0x3ee8b2220,0x648a0000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x78dc92110,0x601412000),0x36e8b2220,0x648a0000,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩,
      ⟨(0x66398a420,0x63808000),0x3468f2220,0x448e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e398a420,0x63808000),0x3c68f2220,0x448e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6639aa420,0x63828000),0x3668f2220,0x648e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e39aa420,0x63828000),0x3e68f2220,0x648e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x66399a420,0x63808000),0x34e8f2220,0x448e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e399a420,0x63808000),0x3ce8f2220,0x448e0000,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x3ee8f2220,0x648e0000),0x3ee8f2220,0x648e0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x78d4f2210,0x5014d0000),0x36e8f2220,0x648e0000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x762908420,0x60900400), (0x662928420,0x62828000), (0x6e2928420,0x62828000),
      (0x7258a0210,0x125800200), (0x7a6850808,0xa6800008), (0x6a3928810,0xa3828000),
      (0x6e3928420,0x63828000), (0x66290a420,0x62808000), (0x6e290a420,0x62808000),
      (0x662918420,0x62808000), (0x6e2918420,0x62808000), (0x666908420,0x60900400),
      (0x766908420,0x60900400), (0x3668b0220,0x648a0000), (0x3e68b0220,0x648a0000),
      (0x6668b0220,0x608b0000), (0x6e68b0220,0x608b0000), (0x36c8b0220,0x648a0000),
      (0x3ec8b0220,0x648a0000), (0x34e8b0220,0x448a0000), (0x3ce8b0220,0x448a0000),
      (0x3ee8b0220,0x648a0000), (0x6a3918810,0xa3808000), (0x6e3918420,0x63808000),
      (0x5a3d28810,0xa3920000), (0x5e3d28420,0x63920000), (0x78d4b0210,0x501490000),
      (0x66390a420,0x63808000), (0x6e390a420,0x63808000), (0x6a5988810,0xa0980010),
      (0x7a5988810,0xa0980010), (0x5639a8420,0x63920000), (0x5e39a8420,0x63920000),
      (0x6639a8420,0x63828000), (0x6e39a8420,0x63828000), (0x5635a8420,0x63120000),
      (0x5e35a8420,0x63120000), (0x3ee8f0220,0x648e0000), (0x663998420,0x63808000),
      (0x6e3998420,0x63808000), (0x6639b8420,0x63828000), (0x6e39b8420,0x63828000),
      (0x74e4f0408,0x5024d0000), (0x666898220,0x60890000), (0x6e6898220,0x60890000),
      (0x56ad22120,0x60c22000), (0x5ead22120,0x60c22000), (0x666892220,0x60890000),
      (0x6e6892220,0x60890000), (0x56aca2120,0x60c22000), (0x5eaca2120,0x60c22000),
      (0x56a5a2120,0x60422000), (0x5ea5a2120,0x60422000), (0x3eeca2120,0x68822000),
      (0x78dc92110,0x601412000), (0x66398a420,0x63808000), (0x6e398a420,0x63808000),
      (0x6639aa420,0x63828000), (0x6e39aa420,0x63828000), (0x66399a420,0x63808000),
      (0x6e399a420,0x63808000), (0x3ee8f2220,0x648e0000), (0x78d4f2210,0x5014d0000)]

def extra : List Key :=
  []

theorem aligned :
    host = representative 1844 ∧
    keys = [representative 574, representative 576, representative 578, representative 581,
      representative 582, representative 583, representative 584, representative 586,
      representative 588, representative 590, representative 593, representative 597,
      representative 600, representative 602, representative 604, representative 606,
      representative 608, representative 614, representative 616, representative 628,
      representative 630, representative 633, representative 681, representative 683,
      representative 686, representative 687, representative 742, representative 914,
      representative 915, representative 917, representative 918, representative 919,
      representative 920, representative 921, representative 922, representative 924,
      representative 925, representative 926, representative 957, representative 959,
      representative 960, representative 961, representative 967, representative 1054,
      representative 1057, representative 1059, representative 1062, representative 1067,
      representative 1069, representative 1073, representative 1075, representative 1080,
      representative 1083, representative 1085, representative 1109, representative 1837,
      representative 1838, representative 1840, representative 1841, representative 1842,
      representative 1843, representative 1844, representative 1849] ∧
    cohort = [representative 574, representative 576, representative 578, representative 581,
      representative 582, representative 583, representative 584, representative 586,
      representative 588, representative 590, representative 593, representative 597,
      representative 600, representative 602, representative 604, representative 606,
      representative 608, representative 614, representative 616, representative 628,
      representative 630, representative 633, representative 681, representative 683,
      representative 686, representative 687, representative 742, representative 914,
      representative 915, representative 917, representative 918, representative 919,
      representative 920, representative 921, representative 922, representative 924,
      representative 925, representative 926, representative 957, representative 959,
      representative 960, representative 961, representative 967, representative 1054,
      representative 1057, representative 1059, representative 1062, representative 1067,
      representative 1069, representative 1073, representative 1075, representative 1080,
      representative 1083, representative 1085, representative 1109, representative 1837,
      representative 1838, representative 1840, representative 1841, representative 1842,
      representative 1843, representative 1844, representative 1849] ∧
    extra = [] := by decide +kernel

theorem checked : keys.length = 63 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 63 ∧ cohort.Nodup ∧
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
    keys.length = 63 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1844Keys
