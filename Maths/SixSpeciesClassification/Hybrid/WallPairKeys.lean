import Maths.SixSpeciesClassification.Hybrid.Wall1201Keys
import Maths.SixSpeciesClassification.Hybrid.Wall421Keys

/-! The 23 first assignments and the two additional matches in the 557-key group. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallPair
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open CertificateOrbits (keyScore score_of_realizes)
open Coverage.Points (Key representative)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def original : List Key := Wall1201Keys.keys ++ Wall421Keys.firstKeys

def keys : List Key := Wall1201Keys.keys ++ Wall421Keys.keys

theorem split : keys = original ++ Wall421Keys.extraKeys := by
  unfold keys original
  rw [Wall421Keys.partition,List.append_assoc]

theorem named : original.length = 23 ∧ original.Nodup ∧
    Wall421Keys.extraKeys = [representative 38, representative 334] := by decide +kernel

theorem checked : keys.length = 25 ∧ keys.Nodup := by decide +kernel

theorem included : ∀ k ∈ original, k ∈ keys := by
  intro k hk
  rw [split]
  exact List.mem_append.mpr (.inl hk)

theorem scores_increasing :
    ((keys.map keyScore).insertionSort (· ≤ ·)).IsChain (· < ·) := by decide +kernel

theorem scores_distinct : (keys.map keyScore).Nodup :=
  (List.perm_insertionSort (· ≤ ·) (keys.map keyScore)).nodup
    ((List.isChain_iff_pairwise.mp scores_increasing).imp fun h => ne_of_lt h)

theorem orbit_unique (B : Interaction) (k : Nat × Nat) (hk : k ∈ keys)
    (l : Nat × Nat) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on checked.2).mp scores_distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem distinct_orbits :
    keys.length = 25 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``split, ``named, ``checked, ``included, ``scores_increasing, ``scores_distinct, ``orbit_unique, ``distinct_orbits] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.WallPair
