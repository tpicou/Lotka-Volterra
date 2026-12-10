import Maths.LotkaVolterraObstructions.Obstructions
import Maths.SixSpeciesClassification.ProfileAFlowExistence
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The cycle condition supplies a global positive flow and a uniform eventual
upper bound, for every realization and every growth vector. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample Filter
open RelayChain.Obstructions (Pattern Admissible)

/-- Rows are recipients, columns are sources. -/
def graph (A : Interaction) (hn : ∀ i, A i i < 0) : Pattern :=
  ⟨Fin 6, inferInstance, A, hn⟩

private def PositiveWalk (A : Interaction) (x : ℕ → Fin 6) (n : ℕ) : Prop :=
  ∀ k < n, 0 < A (x (k+1)) (x k)

/-- Seven visits repeat a species. A shortest interval between equal visits
is a simple cycle whose directed steps still satisfy the given relation. -/
theorem cycle_of_six_steps (R : Fin 6 → Fin 6 → Prop) (x : ℕ → Fin 6)
    (walk : ∀ k < 6, R (x (k+1)) (x k)) :
    ∃ d : ℕ, ∃ v : Fin (d+1) ↪ Fin 6, ∀ i, R (v (finRotate _ i)) (v i) := by
  classical
  let repeatAt (d : ℕ) := ∃ a, a+d+1 ≤ 6 ∧ x a = x (a+d+1)
  have collision (i j : Fin 7) (lt : i < j) (eq : x i = x j) : ∃ d, repeatAt d := by
    refine ⟨j.val-i.val-1, i.val, ?_, ?_⟩
    · have := j.isLt; omega
    · convert eq using 2; omega
  have repeats : ∃ d, repeatAt d := by
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 7 => x i)
      (by simp)
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact collision i j lt eq
    · exact collision j i gt eq.symm
  let d := Nat.find repeats
  obtain ⟨a, lim, eq⟩ : repeatAt d := Nat.find_spec repeats
  have unique (i j : Fin (d+1)) (lt : i < j) : x (a+i) ≠ x (a+j) := by
    intro dup
    have bd : j.val-i.val-1 < d := by have := j.isLt; omega
    apply Nat.find_min repeats bd
    refine ⟨a+i, by omega, ?_⟩
    convert dup using 2; omega
  let v : Fin (d+1) ↪ Fin 6 :=
    ⟨fun i => x (a+i), fun i j h => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact unique i j lt h
      · exact unique j i gt h.symm⟩
  refine ⟨d,v,fun i => ?_⟩
  change R (x (a+(finRotate _ i).val)) (x (a+i))
  rw [coe_finRotate]
  split_ifs with last
  · subst i
    simpa only [Nat.add_zero, Fin.val_last, ← eq] using walk (a+d) (by omega)
  · simpa only [Nat.add_assoc] using walk (a+i) (by have := i.isLt; omega)

private theorem no_six_step_walk {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (x : ℕ → Fin 6) (walk : PositiveWalk A x 6) : False := by
  obtain ⟨d,v,step⟩ := cycle_of_six_steps (fun i j => 0 < A i j) x walk
  have orbit (i j : Fin (d+1)) : ∃ n : ℕ, (finRotate _)^[n] i = j := by
    refine ⟨(j-i).val, ?_⟩
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
    abel
  obtain ⟨i, neg, _⟩ := ha v (finRotate _) orbit fun i =>
    ⟨fun h => (hn _).not_gt (h ▸ step i), (step i).ne'⟩
  exact neg.not_gt (step i)

/-- Rank each species by the length of the longest positive walk ending at it. -/
theorem positive_rank_of_admissible {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) : ∃ rank, DissipativeBounds.PositiveRanked A rank := by
  classical
  let walks (i : Fin 6) := (Finset.range 6).filter fun n =>
    ∃ x : ℕ → Fin 6, PositiveWalk A x n ∧ x n = i
  have nonempty (i) : (walks i).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨by decide, fun _ => i, by simp [PositiveWalk], rfl⟩⟩
  let rank i := (walks i).max' (nonempty i)
  refine ⟨rank, fun i j _ edge => ?_⟩
  obtain ⟨range, x, hx, endj⟩ := Finset.mem_filter.mp ((walks j).max'_mem (nonempty j))
  let n := rank j
  let y k := if k ≤ n then x k else i
  have hy : PositiveWalk A y (n+1) := by
    intro k hk
    by_cases h : k < n
    · simpa [y, h.le, Nat.succ_le_of_lt h] using hx k h
    · have eq : k = n := by omega
      subst k
      simpa [y, show x n = j from endj] using edge
  have bound : n+1 < 6 := by
    have hn6 : n < 6 := Finset.mem_range.mp range
    by_contra fail
    have eq : n+1 = 6 := by omega
    exact no_six_step_walk hn ha y (eq ▸ hy)
  have mem : n+1 ∈ walks i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr bound, y, hy, by simp [y]⟩
  exact Finset.le_max' (walks i) _ mem

/-- Every admissible realization has a global positive solution from every
positive starting state and a common eventual upper bound for all such solutions. -/
theorem admissible_global_bounds {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (r : State) :
    (∀ z : State, (∀ i, 0 < z i) → ∃ x : ℝ → State, x 0 = z ∧ Solution A r x ∧
      ∀ t ≥ 0, ∀ i, 0 < x t i) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ → State, (∀ i, 0 < x 0 i) → Solution A r x →
      ∀ᶠ t in atTop, ∀ i, 0 < x t i ∧ x t i < M := by
  obtain ⟨rank, hr⟩ := positive_rank_of_admissible hn ha
  refine ⟨?_, DissipativeBounds.uniform_eventual_upper A r rank hr hn⟩
  intro z hz
  obtain ⟨x, h0, hx, _⟩ := ProfileAFlowExistence.exists_ranked_solution A r z rank hr hn
    (fun i => (hz i).le)
  exact ⟨x, h0, hx, DissipativeBounds.solution_positive A r x hx (h0 ▸ hz)⟩

end Maths.SixSpeciesClassification
