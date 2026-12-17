import Maths.SixSpeciesClassification.CondensedCatalogue

/-! A relabelling invariant for the 680-class certificate cohort.
The table is sorted by the invariant so that a linear number of comparisons
suffices. Separation is asserted only for this list. -/
namespace Maths.SixSpeciesClassification.CertificateOrbits
open Maths.Counterexample CondensedFacetRules CondensedFacetTransport

def keys : List (Nat × Nat) := condensedRows%
  (include_str "../../research/six-species-classification/ring-rows/cohort.tsv")

def weight (c : Fin 6 → Fin 6 → Nat) (i j : Fin 6) : Nat :=
  (1 + c i j + 3 * c j i)^2

def degree (c : Fin 6 → Fin 6 → Nat) (i : Fin 6) : Nat :=
  ∑ j, weight c i j

/-- Count weighted walks of length two from each species, square, then sum. -/
def score (c : Fin 6 → Fin 6 → Nat) : Nat :=
  ∑ i, (∑ j, weight c i j * degree c j)^2

theorem score_relabel (c : Fin 6 → Fin 6 → Nat) (σ : Equiv.Perm (Fin 6)) :
    score (fun i j => c (σ i) (σ j)) = score c := by
  let row (i : Fin 6) := (∑ j, weight c i j * degree c j)^2
  refine Eq.trans ?_ (Equiv.sum_comp σ row)
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun n : Nat => n^2)
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun j => weight c (σ i) j * degree c j))
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun n : Nat => weight c (σ i) (σ j) * n)
    (Equiv.sum_comp σ (weight c (σ j)))

def keyScore (k : Nat × Nat) : Nat :=
  score fun i j => (pattern k.1 k.2 i j).val

private noncomputable def signValue (x : ℝ) : Nat :=
  if 0 < x then 1 else if x < 0 then 2 else 0

theorem score_of_realizes (B : Interaction) (k : Nat × Nat) (σ : Equiv.Perm (Fin 6))
    (h : Realizes k.1 k.2 (relabel σ B)) :
    keyScore k = score (fun i j => signValue (B i j)) := by
  refine Eq.trans ?_ (score_relabel (fun i j => signValue (B i j)) σ)
  apply congrArg score
  funext i j
  change (pattern k.1 k.2 i j).val = signValue (relabel σ B i j)
  have spec := ProfileACanonical.realizesSign_exact _ _ (h i j)
  unfold signValue
  simp only [spec.2.1,spec.2.2]
  generalize pattern k.1 k.2 i j = s
  fin_cases s <;> decide

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem table_checked :
    keys.length = 680 ∧
    ∀ k ∈ keys, k.1 < 2^36 ∧ k.1 &&& k.2 = k.2 ∧ k.1 &&& 0x810204081 = 0 := by
  decide +kernel

theorem increasing : (keys.map keyScore).IsChain (· < ·) := by
  decide +kernel

theorem distinct : (keys.map keyScore).Nodup :=
  (List.isChain_iff_pairwise.mp increasing).imp (fun h => ne_of_lt h)

theorem orbit_unique (B : Interaction) (k : Nat × Nat) (hk : k ∈ keys)
    (l : Nat × Nat) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on (distinct.of_map keyScore)).mp distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem representative (k : Nat × Nat) : ∃ B : Interaction, Realizes k.1 k.2 B := by
  have entry (s : ProfileACanonical.ArcSign) :
      ProfileACanonical.RealizesSign s (if s = 2 then -1 else if s = 1 then 1 else 0) := by
    fin_cases s <;> norm_num [ProfileACanonical.RealizesSign]
  refine ⟨fun i j => if pattern k.1 k.2 i j = 2 then -1 else
    if pattern k.1 k.2 i j = 1 then 1 else 0,?_⟩
  exact fun i j => entry (pattern k.1 k.2 i j)

/-- The signed keys in the certificate cohort represent 680 distinct orbits.
This is a statement about this table, independent of any permanence verdicts. -/
theorem orbit_count :
    keys.length = 680 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨table_checked.1,distinct.of_map keyScore,fun k _ => representative k,orbit_unique⟩

end Maths.SixSpeciesClassification.CertificateOrbits
