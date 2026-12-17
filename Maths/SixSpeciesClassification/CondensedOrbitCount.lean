import Maths.SixSpeciesClassification.CondensedCatalogue

/-! A relabelling invariant distinguishes the 139 signed rows. The codes
are those of `pattern`: 0 for absence, 1 for a positive entry and 2 for a
negative entry. Separation here is a checked property of this table. -/
namespace Maths.SixSpeciesClassification.CondensedCatalogue
open Maths.Counterexample CondensedFacetRules CondensedFacetTransport

def orbitScore (c : Fin 6 → Fin 6 → Nat) : Nat :=
  ∑ i, (∑ j, (c i j + 3 * c j i)^2)^2

def keyScore (k : Nat × Nat) : Nat :=
  orbitScore fun i j => (pattern k.1 k.2 i j).val

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem scores_distinct : (keys.map keyScore).Nodup := by decide +kernel

theorem orbitScore_relabel (c : Fin 6 → Fin 6 → Nat) (σ : Equiv.Perm (Fin 6)) :
    orbitScore (fun i j => c (σ i) (σ j)) = orbitScore c := by
  let entry (i j : Fin 6) := (c i j + 3 * c j i)^2
  let row (i : Fin 6) := (∑ j, entry i j)^2
  refine Eq.trans ?_ (Equiv.sum_comp σ row)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun n : Nat => n^2) (Equiv.sum_comp σ (entry (σ i)))

private noncomputable def code (x : ℝ) : Nat :=
  if 0 < x then 1 else if x < 0 then 2 else 0

theorem keyScore_of_realizes (B : Interaction) (k : Nat × Nat) (σ : Equiv.Perm (Fin 6))
    (h : Realizes k.1 k.2 (relabel σ B)) :
    keyScore k = orbitScore (fun i j => code (B i j)) := by
  refine Eq.trans ?_ (orbitScore_relabel (fun i j => code (B i j)) σ)
  apply congrArg orbitScore
  funext i j
  change (pattern k.1 k.2 i j).val = code (relabel σ B i j)
  have spec := ProfileACanonical.realizesSign_exact _ _ (h i j)
  unfold code
  simp only [spec.2.1,spec.2.2]
  generalize pattern k.1 k.2 i j = s
  fin_cases s <;> decide

/-- Each realization belongs to at most one listed key, even if matching
two keys uses two different choices of species labels. -/
theorem orbit_unique (B : Interaction) (k : Nat × Nat) (hk : k ∈ keys)
    (l : Nat × Nat) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on table_checked.2.1).mp scores_distinct k hk l hl
    ((keyScore_of_realizes B k σ hσ).trans (keyScore_of_realizes B l τ hτ).symm)

/-- Every listed sign pattern has a real representative and no representative
can correspond to two keys in the list. -/
theorem orbit_count :
    keys.length = 139 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨table_checked.1,table_checked.2.1,?_,orbit_unique⟩
  have entry (s : ProfileACanonical.ArcSign) :
      ProfileACanonical.RealizesSign s (if s = 2 then -1 else if s = 1 then 1 else 0) := by
    fin_cases s <;> norm_num [ProfileACanonical.RealizesSign]
  intro k _
  refine ⟨fun i j => if pattern k.1 k.2 i j = 2 then -1 else
    if pattern k.1 k.2 i j = 1 then 1 else 0,?_⟩
  exact fun i j => entry (pattern k.1 k.2 i j)

end Maths.SixSpeciesClassification.CondensedCatalogue
