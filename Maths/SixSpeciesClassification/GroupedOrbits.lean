import Maths.SixSpeciesClassification.CondensedOrbitCount

/-! The grouped-discriminant table and the earlier condensed-growth table
are disjoint even up to simultaneous relabelling of all six species. -/
namespace Maths.SixSpeciesClassification.GroupedRows
open Maths.Counterexample CondensedFacetRules CondensedFacetTransport
open CondensedCatalogue (orbitScore orbitScore_relabel)

def keys : List (Nat × Nat) := condensedRows%
  (include_str "../../research/six-species-classification/grouped-discriminants.tsv")

def combined : List (Nat × Nat) := CondensedCatalogue.keys ++ keys

/-- Shifting all three sign codes by one distinguishes the larger list. -/
def score (k : Nat × Nat) : Nat :=
  orbitScore fun i j => (pattern k.1 k.2 i j).val + 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem scores : combined.length = 147 ∧ combined.Nodup ∧
    (combined.map score).Nodup := by decide +kernel

private noncomputable def signValue (x : ℝ) : Nat :=
  if 0 < x then 2 else if x < 0 then 3 else 1

theorem score_of_realizes (B : Interaction) (k : Nat × Nat) (σ : Equiv.Perm (Fin 6))
    (h : Realizes k.1 k.2 (relabel σ B)) :
    score k = orbitScore (fun i j => signValue (B i j)) := by
  refine Eq.trans ?_ (orbitScore_relabel (fun i j => signValue (B i j)) σ)
  apply congrArg orbitScore
  funext i j
  change (pattern k.1 k.2 i j).val + 1 = signValue (relabel σ B i j)
  have spec := ProfileACanonical.realizesSign_exact _ _ (h i j)
  unfold signValue
  simp only [spec.2.1,spec.2.2]
  generalize pattern k.1 k.2 i j = s
  fin_cases s <;> decide

theorem distinct_orbits :
    combined.length = 147 ∧ combined.Nodup ∧
    (∀ k ∈ combined, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ combined → ∀ l ∈ combined,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨scores.1,scores.2.1,?_,?_⟩
  · have entry (s : ProfileACanonical.ArcSign) :
        ProfileACanonical.RealizesSign s (if s = 2 then -1 else if s = 1 then 1 else 0) := by
      fin_cases s <;> norm_num [ProfileACanonical.RealizesSign]
    intro k _
    refine ⟨fun i j => if pattern k.1 k.2 i j = 2 then -1 else
      if pattern k.1 k.2 i j = 1 then 1 else 0,?_⟩
    exact fun i j => entry (pattern k.1 k.2 i j)
  · rintro B k hk l hl ⟨σ,hσ⟩ ⟨τ,hτ⟩
    exact (List.nodup_map_iff_inj_on scores.2.1).mp scores.2.2 k hk l hl
      ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

end Maths.SixSpeciesClassification.GroupedRows
