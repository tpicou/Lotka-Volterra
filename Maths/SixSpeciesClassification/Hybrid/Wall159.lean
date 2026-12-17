import Maths.SixSpeciesClassification.Hybrid.Wall1347Joint
import Maths.SixSpeciesClassification.Hybrid.WallExtra16

/-! The 143 determinant assignments and sixteen further matches are
distinct up to relabeling. Every one follows from the same two optional
templates, without using the other determinant templates. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall159
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open CertificateOrbits (keyScore score_of_realizes)
open Coverage.Points (Key)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Key := Wall1347Joint.keys ++ WallExtra16.keys

theorem separate : ∀ k ∈ WallExtra16.keys, k ∉ Wall1347Joint.keys := by
  decide +kernel

theorem checked : keys.length = 159 ∧ keys.Nodup := by
  unfold keys
  refine ⟨?_,List.nodup_append.mpr ⟨Wall1347Joint.checked.2,WallExtra16.checked.2,?_⟩⟩
  · rw [List.length_append,Wall1347Joint.checked.1,WallExtra16.checked.1]
  · intro k hk l hl eq
    subst l
    exact separate k hl hk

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

/-- All 159 keys have realizations, and no two distinct keys on the
list can be realized by relabelings of the same interaction matrix. -/
theorem distinct_orbits :
    keys.length = 159 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

theorem disjoint_orbits (B : Interaction) (k l : Key)
    (hk : k ∈ Wall1347Joint.keys) (hl : l ∈ WallExtra16.keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : False := by
  have eq := orbit_unique B k (List.mem_append.mpr (.inl hk)) l
    (List.mem_append.mpr (.inr hl)) a b
  subst l
  exact separate k hl hk

theorem resolved : Coverage.Extra.Resolves keys :=
  Coverage.Extra.join Wall1347Joint.resolved WallExtra16.resolved

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

theorem one_hundred_fifty_nine :
    keys.length = 159 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Coverage.Points.Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨distinct_orbits.1,distinct_orbits.2.1,distinct_orbits.2.2.1,distinct_orbits.2.2.2,end_to_end⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``separate,``checked,``scores_increasing,``scores_distinct,``orbit_unique,``distinct_orbits,
      ``disjoint_orbits,``resolved,``end_to_end,``one_hundred_fifty_nine] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Wall159
