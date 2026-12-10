import Maths.SixSpeciesClassification.AdmissibleBoundary

/-! The ordered-invasion test for actual resident equilibria. The ordering
can depend on the realization. At each feasible proper support the test
requires a strict rate for the first missing species. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample RelayChain.Obstructions ProfileACompactFlow
open InvariantPhysicalMeans

/-- In the order σ, the first missing species at each physical proper
equilibrium has strictly positive growth. -/
def OrderedInvasion (B : Interaction) (r : State) (σ : Equiv.Perm (Fin 6)) : Prop :=
  ∀ (S : Finset (Fin 6)) (x : State),
    (∀ i ∈ S, 0 < x i ∧ perCapita B r x i = 0) → (∀ i ∉ S, x i = 0) →
    ∀ k, (∀ j < k, σ j ∈ S) → σ k ∉ S → 0 < perCapita B r x (σ k)

private theorem all_present (w : Finset (Fin 6) → ℝ) (g : Finset (Fin 6) → State)
    (hw : ∀ S, 0 ≤ w S) (σ : Equiv.Perm (Fin 6))
    (resident : ∀ S, 0 < w S → ∀ i ∈ S, g S i = 0)
    (invades : ∀ S, 0 < w S → ∀ k, (∀ j < k, σ j ∈ S) → σ k ∉ S → 0 < g S (σ k))
    (means : ∀ i, (∑ S, w S * g S i) ≤ 0) :
    ∀ S, 0 < w S → S = Finset.univ := by
  classical
  have present (k : Fin 6) : ∀ S, 0 < w S → σ k ∈ S := by
    induction k using WellFoundedLT.induction with
    | ind k prev =>
      intro S hS
      by_contra absent
      have lower (T : Finset (Fin 6)) : 0 ≤ w T * g T (σ k) := by
        by_cases pos : 0 < w T
        · by_cases mem : σ k ∈ T
          · rw [resident _ pos _ mem, mul_zero]
          · exact (mul_pos pos (invades _ pos _ (fun j hj => prev j hj T pos) mem)).le
        · rw [le_antisymm (le_of_not_gt pos) (hw T), zero_mul]
      have strict := mul_pos hS (invades _ hS _ (fun j hj => prev j hj S hS) absent)
      have inc := Finset.single_le_sum (f := fun T => w T * g T (σ k))
        (fun T _ => lower T) (Finset.mem_univ S)
      exact (means (σ k)).not_gt (strict.trans_le inc)
  intro S hS
  apply Finset.eq_univ_of_forall
  intro i
  obtain ⟨k,rfl⟩ := σ.surjective i
  exact present k S hS

/-- The ordered-invasion test implies the common eventual interior box for
all positive trajectories of an arbitrary cycle-admissible realization. -/
theorem admissible_permanent_of_ordered_invasion {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State) (σ : Equiv.Perm (Fin 6))
    (test : OrderedInvasion B r σ) : Permanent B r := by
  classical
  by_contra bad
  obtain ⟨w,x,nonneg,total,empty,residents,means⟩ := failure_face_weights hn ha r bad
  have full := all_present w (fun S => perCapita B r (x S)) nonneg σ
    (fun S h i hi => ((residents S h).1 i hi).2)
    (fun S h => test S _ (residents S h).1 (residents S h).2)
    means
  have zero (S) : w S = 0 := by
    by_contra nz
    obtain rfl := full S (lt_of_le_of_ne (nonneg S) (Ne.symm nz))
    exact nz empty
  change (∑ S, w S) = 1 at total
  simp only [zero, Finset.sum_const_zero, zero_ne_one] at total

end Maths.SixSpeciesClassification
