import Maths.SixSpeciesClassification.Hybrid.Wall1347Keys
import Maths.SixSpeciesClassification.CertificateOrbits
import Mathlib.Data.List.Sort

/-! The 48 keys selected by the optional point-1347 template belong to
distinct signed orbits. The weighted walk invariant only needs to
separate the keys on this list. No dynamical assumption is used. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall1347
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open CertificateOrbits (keyScore score_of_realizes)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem scores_increasing :
    ((keys.map keyScore).insertionSort (· ≤ ·)).IsChain (· < ·) := by
  decide +kernel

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

/-- All 48 keys have realizations, and no two distinct keys on the
list can be realized by relabelings of the same interaction matrix. -/
theorem distinct_orbits :
    keys.length = 48 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``scores_increasing,``scores_distinct,``orbit_unique,``distinct_orbits] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Wall1347
