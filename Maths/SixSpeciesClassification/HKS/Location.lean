import Maths.SixSpeciesClassification.GraphDecision
import Maths.SixSpeciesClassification.Relabeling
import Mathlib.Logic.Equiv.Fintype

/-! Locate a signed simple cycle in a six-species host. The finite graph
test puts a failed cycle into cyclic coordinates. Any rotation of the
resulting sign word can then be moved to the first species of the host. -/
namespace Maths.SixSpeciesClassification.HKS
open Maths.Counterexample
open RelayChain.Obstructions (Admissible)

private theorem failed_cycle (A : Interaction) (hn : ∀ i, A i i < 0)
    (bad : ¬ Admissible (graph A hn)) :
    ∃ (d : Fin 6) (v : Fin (d.val+1) ↪ Fin 6),
      (∀ i, v i ≠ v (finRotate _ i) ∧ A (v (finRotate _ i)) (v i) ≠ 0) ∧
      ¬ ∃! i, A (v (finRotate _ i)) (v i) < 0 := by
  let B : GraphDecision.Input := fun i j =>
    if A i j < 0 then -1 else if 0 < A i j then 1 else 0
  have signs : SameSigns (fun i j => (B i j : ℝ)) A := by
    intro i j
    rcases lt_trichotomy (A i j) 0 with h | h | h
    · norm_num [B, h, h.not_gt]
    · norm_num [B, h]
    · norm_num [B, h, h.not_gt]
  have neg (i j) : B i j < 0 ↔ A i j < 0 :=
    (Int.cast_lt_zero (R := ℝ)).symm.trans (signs i j).1
  have pos (i j) : 0 < B i j ↔ 0 < A i j :=
    (Int.cast_pos (R := ℝ)).symm.trans (signs i j).2
  have nz (i j) : B i j ≠ 0 ↔ A i j ≠ 0 := by
    rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt, neg, pos]
  by_contra none
  apply bad
  apply (GraphDecision.cycleAccepts_iff B A hn signs).mp
  simp only [GraphDecision.cycleAccepts, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq]
  intro d v _ inj edges
  by_contra fail
  apply none
  refine ⟨d, ⟨v, inj⟩, fun i => ⟨(edges i).1, (nz _ _).mp (edges i).2⟩, ?_⟩
  rintro ⟨i, hi, unique⟩
  exact fail ⟨i, (neg _ _).mpr hi, fun j h => unique j ((neg _ _).mp h)⟩

private theorem word_product {m : ℕ} (x : Fin m → ℝ) (nz : ∀ i, x i ≠ 0)
    (nonpos : (∏ i, x i) ≤ 0) :
    (∏ i, if decide (0 < x i) then (1 : ℤ) else -1) < 0 := by
  let s (i) : ℤ := if decide (0 < x i) then 1 else -1
  have aligned : 0 < ∏ i, x i * (s i : ℝ) := by
    apply Finset.prod_pos
    intro i _
    rcases lt_or_gt_of_ne (nz i) with h | h
    · simp [s, h.not_gt, h]
    · simp [s, h]
  rw [Finset.prod_mul_distrib, ← Int.cast_prod] at aligned
  exact Int.cast_lt_zero.mp (neg_of_mul_pos_right aligned nonpos)

/-- If no simple cycle has positive product, a violation of admissibility
gives a word of negative sign product without a unique negative letter.
Every rotation is realized on the initial segment of some relabeling.
Rows are recipients and a true letter denotes a positive edge. -/
theorem locate_bad_cycle (A : Interaction) (hn : ∀ i, A i i < 0)
    (bad : ¬ Admissible (graph A hn))
    (nonpos : ∀ (d : ℕ) (v : Fin (d+1) ↪ Fin 6), (∀ i, v i ≠ v (finRotate _ i)) →
      (∏ i, A (v (finRotate _ i)) (v i)) ≤ 0) :
    ∃ (d : Fin 6) (w : Fin (d.val+1) → Bool),
      2 ≤ d.val + 1 ∧ (∏ i, if w i then (1 : ℤ) else -1) < 0 ∧ (¬ ∃! i, w i = false) ∧
      ∀ k : Fin (d.val+1), ∃ σ : Equiv.Perm (Fin 6), ∀ i : Fin (d.val+1),
        let b := relabel σ A (Fin.castLE (Nat.succ_le_of_lt d.isLt) (finRotate _ i))
          (Fin.castLE (Nat.succ_le_of_lt d.isLt) i)
        (w (i + k) = false → b < 0) ∧ (w (i + k) = true → 0 < b) := by
  obtain ⟨d, v, edges, many⟩ := failed_cycle A hn bad
  let x (i) := A (v (finRotate _ i)) (v i)
  let w (i) := decide (0 < x i)
  have neg (i) : w i = false ↔ x i < 0 := by
    rcases lt_or_gt_of_ne (show x i ≠ 0 from (edges i).2) with h | h <;>
      simp [w, h, h.not_gt]
  have length : 2 ≤ d.val + 1 := by
    by_contra short
    have next := (finRotate _ (0 : Fin (d.val+1))).isLt
    exact (edges 0).1 (congrArg v (Fin.ext (by simp only [Fin.val_zero]; omega)))
  refine ⟨d, w, length, word_product x (fun i => (edges i).2)
    (nonpos _ v (fun i => (edges i).1)), ?_, ?_⟩
  · rintro ⟨i, hi, unique⟩
    exact many ⟨i, (neg i).mp hi, fun j h => unique j ((neg j).mpr h)⟩
  intro k
  let f : Fin (d.val+1) → Fin 6 := Fin.castLE (Nat.succ_le_of_lt d.isLt)
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (show (f i).val = (f j).val from congrArg Fin.val h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f (fun i => v (i + k))
    inj (v.injective.comp (finCycle k).injective)
  refine ⟨σ, fun i => ?_⟩
  have rotate : finRotate _ i + k = finRotate _ (i + k) := by
    rw [finRotate_apply, finRotate_apply, add_right_comm]
  change (w (i + k) = false → A (σ (f (finRotate _ i))) (σ (f i)) < 0) ∧
    (w (i + k) = true → 0 < A (σ (f (finRotate _ i))) (σ (f i)))
  rw [hσ, hσ, rotate]
  exact ⟨(neg _).mp, of_decide_eq_true⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``locate_bad_cycle] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.HKS
