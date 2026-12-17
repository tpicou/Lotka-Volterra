import Maths.SixSpeciesClassification.Hybrid.EightRows368
import Maths.SixSpeciesClassification.Hybrid.Outer66
import Maths.SixSpeciesClassification.CertificateOrbits

/-! The 33 new signed assignments to the fifteen-entry template.
Both the forward and inverse permutations are checked on each key. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio368Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def templates : List Key := [(0x5ebcb0810,0xa3ca0000)]

def rows : List (Key × OptionalPilot.Row) :=
  [ ((0x5ebcb0810,0xa3ca0000),⟨(0x5ea920420,0x122900020),0x5e98a0810,0xa18a0000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5ee920420,0x126900020),0x5eb8a0810,0xa38a0000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x723c20404,0x122800004),0x5a90b0810,0xa10a0000,![3,0,1,2,4,5],![1,2,3,0,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x7a3c20404,0x122800004),0x5e90b0810,0xa10a0000,![3,0,1,2,4,5],![1,2,3,0,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x6a5c22810,0xa1822000),0x5a98b0810,0xa18a0000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x6e5c22810,0xa1822000),0x5e98b0810,0xa18a0000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x1eac11810,0xc0411000),0x54b8b0810,0x38a0000,![1,0,3,2,5,4],![1,0,3,2,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x6c7c22810,0x83822000),0x5cb8b0810,0x838a0000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x7a7c20404,0x126800004),0x5eb0b0810,0xa30a0000,![3,0,1,2,4,5],![1,2,3,0,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x6e7c22810,0xa3822000),0x5eb8b0810,0xa38a0000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5e8c22420,0x4c0422000),0x52b4b0810,0x234a0000,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5eac21810,0x4c0421000),0x56b4b0810,0x234a0000,![1,0,3,2,5,4],![1,0,3,2,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5ee520420,0x126500020),0x5eb4a0810,0xa34a0000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5ebc22420,0x4c2422000),0x5eb4b0810,0xa34a0000,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5acc50820,0x24c40800),0x569ca0810,0x21ca0000,![1,2,0,3,4,5],![2,0,1,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5ead20420,0x122d00020),0x5e9ca0810,0xa1ca0000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5ced20420,0x106d00020),0x5cbca0810,0x83ca0000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5eed20420,0x126d00020),0x5ebca0810,0xa3ca0000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5e94b0810,0xa14a0000),0x5e94b0810,0xa14a0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5a9cb0810,0xa1ca0000),0x5a9cb0810,0xa1ca0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5e9cb0810,0xa1ca0000),0x5e9cb0810,0xa1ca0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5cbcb0810,0x83ca0000),0x5cbcb0810,0x83ca0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5ebcb0810,0xa3ca0000),0x5ebcb0810,0xa3ca0000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x7a54a0410,0x580480010),0x56b8a0810,0x238a0000,![2,1,0,3,5,4],![2,1,0,3,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5eac11810,0x4c0411000),0x56b8b0810,0x238a0000,![1,0,3,2,5,4],![1,0,3,2,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x7a5ca0410,0x580c80010),0x56bca0810,0x23ca0000,![2,1,0,3,5,4],![2,1,0,3,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x2e6c70810,0xc0c50000),0x54bcb0810,0x3ca0000,![1,0,2,3,5,4],![1,0,2,3,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x6a6c70810,0x480c50000),0x569cb0810,0x21ca0000,![1,0,2,3,5,4],![1,0,2,3,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x6e6c70810,0x4c0c50000),0x56bcb0810,0x23ca0000,![1,0,2,3,5,4],![1,0,2,3,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x2e6cb0420,0xc2c90000),0x58bcb0810,0x83ca0000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x5e8c12420,0x4c0412000),0x52b8b0810,0x238a0000,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x6a9928808,0x2a9008000),0x529cb0810,0x21ca0000,![1,0,2,5,3,4],![1,0,2,4,5,3]⟩),
    ((0x5ebcb0810,0xa3ca0000),⟨(0x6ea928220,0x2ea008000),0x52bcb0810,0x23ca0000,![0,1,2,5,3,4],![0,1,2,4,5,3]⟩) ]

def keys : List Key := rows.map fun p => p.2.key

def cohort : List Key :=
  [(0x5ea920420,0x122900020), (0x5ee920420,0x126900020), (0x723c20404,0x122800004),
      (0x7a3c20404,0x122800004), (0x6a5c22810,0xa1822000), (0x6e5c22810,0xa1822000),
      (0x7a7c20404,0x126800004), (0x6e7c22810,0xa3822000), (0x5eac21810,0x4c0421000),
      (0x5ee520420,0x126500020), (0x5ebc22420,0x4c2422000), (0x5acc50820,0x24c40800),
      (0x5ead20420,0x122d00020), (0x5eed20420,0x126d00020), (0x5e94b0810,0xa14a0000),
      (0x5a9cb0810,0xa1ca0000), (0x5e9cb0810,0xa1ca0000), (0x5ebcb0810,0xa3ca0000),
      (0x7a5ca0410,0x580c80010), (0x6a6c70810,0x480c50000), (0x6e6c70810,0x4c0c50000)]

def extra : List Key :=
  [(0x1eac11810,0xc0411000), (0x6c7c22810,0x83822000), (0x5ced20420,0x106d00020),
      (0x5cbcb0810,0x83ca0000), (0x7a54a0410,0x580480010), (0x5eac11810,0x4c0411000),
      (0x2e6c70810,0xc0c50000), (0x2e6cb0420,0xc2c90000), (0x5e8c12420,0x4c0412000)]

def outside : List Key :=
  [(0x5e8c22420,0x4c0422000), (0x6a9928808,0x2a9008000), (0x6ea928220,0x2ea008000)]

theorem aligned :
    templates = [representative 368] ∧ templates = [Portfolio368Resident.key] ∧
    keys = [representative 122, representative 130, representative 150, representative 151,
      representative 153, representative 154, representative 161, representative 162,
      representative 165, representative 170, representative 200, representative 214,
      representative 241, representative 243, representative 315, representative 316,
      representative 335, representative 336, representative 353, representative 354,
      representative 356, representative 367, representative 368, representative 392,
      representative 397, representative 403, representative 407, representative 408,
      representative 410, representative 422, representative 1005, representative 1017,
      representative 1019] ∧
    cohort = [representative 122, representative 130, representative 150, representative 151,
      representative 153, representative 154, representative 165, representative 170,
      representative 214, representative 241, representative 243, representative 315,
      representative 316, representative 336, representative 353, representative 354,
      representative 356, representative 368, representative 403, representative 408,
      representative 410] ∧
    extra = [representative 161, representative 162, representative 335, representative 367,
      representative 392, representative 397, representative 407, representative 422,
      representative 1005] ∧
    outside = [representative 200, representative 1017, representative 1019] := by decide +kernel

theorem checked : keys.length = 33 ∧ keys.Nodup := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra ∨ k ∈ outside := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem outside_in : ∀ k ∈ outside, k ∈ keys := by decide +kernel

theorem extra_checked : extra.length = 9 ∧ extra.Nodup := by decide +kernel

theorem assignments : rows.all (WallOptional.check templates) = true := by decide +kernel

theorem cycles : ∀ k ∈ templates, GraphDecision.cycleAccepts (signed k.1 k.2) = true := by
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
    keys.length = 33 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

theorem resolved_of_required
    (supplied : WallInput.Required Portfolio368Resident.key) : Extra.Resolves keys := by
  apply Outer66.of_rows assignments cycles
  intro k hk
  rw [aligned.2.1] at hk
  obtain rfl := List.mem_singleton.mp hk
  exact supplied

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``checked, ``split_keys, ``cohort_in, ``extra_in, ``outside_in, ``extra_checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio368Keys
