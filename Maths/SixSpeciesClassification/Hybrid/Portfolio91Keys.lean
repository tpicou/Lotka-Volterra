import Maths.SixSpeciesClassification.Hybrid.Portfolio91Resident
import Maths.SixSpeciesClassification.Hybrid.Outer66
import Maths.SixSpeciesClassification.CertificateOrbits

/-! The six new signed assignments to the full fourteen-entry template.
Both the forward and inverse permutations are checked on each key. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio91Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def templates : List Key := [(0x5ebc30420,0x63c20000)]

def rows : List (Key × OptionalPilot.Row) :=
  [ ((0x5ebc30420,0x63c20000),⟨(0x5eec10820,0x584400020),0x5eb430420,0x63420000,![3,1,0,2,5,4],![2,1,3,0,5,4]⟩),
    ((0x5ebc30420,0x63c20000),⟨(0x5eac30420,0x62c20000),0x5eac30420,0x62c20000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5ebc30420,0x63c20000),⟨(0x1eac30810,0xc0430000),0x58bc30420,0x3c20000,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩),
    ((0x5ebc30420,0x63c20000),⟨(0x5eac30810,0x4c0430000),0x5abc30420,0x23c20000,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩),
    ((0x5ebc30420,0x63c20000),⟨(0x5cbc30420,0x43c20000),0x5cbc30420,0x43c20000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5ebc30420,0x63c20000),⟨(0x5ebc30420,0x63c20000),0x5ebc30420,0x63c20000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩) ]

def keys : List Key := rows.map fun p => p.2.key

def cohort : List Key := [(0x5eec10820,0x584400020), (0x5eac30420,0x62c20000), (0x5ebc30420,0x63c20000)]

def extra : List Key := [(0x1eac30810,0xc0430000), (0x5eac30810,0x4c0430000), (0x5cbc30420,0x43c20000)]

theorem aligned :
    templates = [representative 91] ∧ templates = [Portfolio91Resident.key] ∧
    keys = [representative 44, representative 71, representative 78, representative 81,
      representative 88, representative 91] ∧
    cohort = [representative 44, representative 71, representative 91] ∧
    extra = [representative 78, representative 81, representative 88] := by decide +kernel

theorem checked : keys.length = 6 ∧ keys.Nodup := by decide +kernel

theorem split_keys :
    (∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra) ∧
    (∀ k ∈ cohort, k ∈ keys ∧ k ∉ extra) ∧
    (∀ k ∈ extra, k ∈ keys) ∧ extra.length = 3 ∧ extra.Nodup := by decide +kernel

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
    keys.length = 6 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

theorem resolved_of_required
    (supplied : WallInput.Required Portfolio91Resident.key) : Extra.Resolves keys := by
  apply Outer66.of_rows assignments cycles
  intro k hk
  rw [aligned.2.1] at hk
  obtain rfl := List.mem_singleton.mp hk
  exact supplied

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``checked, ``split_keys, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio91Keys
