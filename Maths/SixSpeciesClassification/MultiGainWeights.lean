import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Nodup

/-! Positive vertex weights from nonexpanding simple cycles. A maximizing
simple path suffices at each vertex, even when some edge weights vanish. -/
namespace Maths.SixSpeciesClassification.MultiGainWeights
noncomputable section

variable {R : Type*}

/-- The path ends at `i`. Its predecessors are listed from nearest to
farthest, so `gain w i [j,k]` is the product along `k → j → i`. -/
def gain (w : R → R → ℝ) : R → List R → ℝ
  | _, [] => 1
  | i, j :: xs => gain w j xs * w j i

private theorem gain_nonneg (w : R → R → ℝ) (nn : ∀ i j, 0 ≤ w i j)
    (i : R) (xs : List R) : 0 ≤ gain w i xs := by
  induction xs generalizing i with
  | nil => exact zero_le_one
  | cons j xs ih => exact mul_nonneg (ih j) (nn j i)

private theorem split_gain (w : R → R → ℝ) (i j : R) (xs ys : List R) :
    gain w i (xs ++ j :: ys) = gain w j ys * gain w i (xs ++ [j]) := by
  induction xs generalizing i with
  | nil => simp [gain]
  | cons k xs ih => simp only [List.cons_append, gain, ih, mul_assoc]

variable [Fintype R]

private theorem best_path (w : R → R → ℝ) (i : R) :
    ∃ xs : List R, (i :: xs).Nodup ∧
      ∀ ys : List R, (i :: ys).Nodup → gain w i ys ≤ gain w i xs := by
  classical
  let words := Finset.univ.image
    (fun v : Σ n : Fin (Fintype.card R + 1), List.Vector R n.val => v.2.toList)
  let paths := words.filter (fun xs => (i :: xs).Nodup)
  have mem (xs : List R) (h : (i :: xs).Nodup) : xs ∈ paths := by
    have len := (List.nodup_cons.mp h).2.length_le_card
    let v : Σ n : Fin (Fintype.card R + 1), List.Vector R n.val :=
      ⟨⟨xs.length,Nat.lt_succ_of_le len⟩,⟨xs,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,h⟩
  obtain ⟨xs,hxs,largest⟩ := paths.exists_max_image (gain w i) ⟨[],mem [] (by simp)⟩
  exact ⟨xs,(Finset.mem_filter.mp hxs).2,fun ys h => largest ys (mem ys h)⟩

/-- Assign zero to missing edges. The simple cycle test includes single
vertices, so loops are allowed provided their weights are at most one. -/
theorem exists_potential (w : R → R → ℝ) (nn : ∀ i j, 0 ≤ w i j)
    (cycles : ∀ (j : R) (xs : List R), (j :: xs).Nodup → gain w j (xs ++ [j]) ≤ 1) :
    ∃ p : R → ℝ, (∀ i, 0 < p i) ∧ ∀ i j, p i * w i j ≤ p j := by
  obtain ⟨xs,hx⟩ := Classical.axiomOfChoice (best_path w)
  refine ⟨fun i => gain w i (xs i),?_,?_⟩
  · intro i
    exact lt_of_lt_of_le (show 0 < gain w i [] from zero_lt_one) ((hx i).2 [] (by simp))
  intro i j
  change gain w j (i :: xs i) ≤ gain w j (xs j)
  by_cases hit : j ∈ i :: xs i
  · -- The last edge closes a simple cycle. Delete it without dividing.
    obtain ⟨a,b,eq⟩ := List.append_of_mem hit
    have nd := (hx i).1
    rw [eq] at nd
    have moved : ((j :: a) ++ b).Nodup := List.nodup_middle.mp nd
    rw [eq,split_gain]
    exact (mul_le_of_le_one_right (gain_nonneg w nn j b) (cycles j a moved.of_append_left)).trans
      ((hx j).2 b nd.of_append_right)
  · exact (hx j).2 _ (List.nodup_cons.mpr ⟨hit,(hx i).1⟩)

/-- Only directed edges contribute a crossing ratio. -/
def edge (E : R → R → Prop) [DecidableRel E] (C : R → R → ℝ) (i j : R) : ℝ :=
  if E i j then max (C i j) 0 / C i i else 0

theorem exists_on_edges (E : R → R → Prop) [DecidableRel E] (C : R → R → ℝ)
    (diag : ∀ i, 0 < C i i)
    (cycles : ∀ (j : R) (xs : List R), (j :: xs).Nodup →
      gain (edge E C) j (xs ++ [j]) ≤ 1) :
    ∃ p : R → ℝ, (∀ i, 0 < p i) ∧
      ∀ i j, E i j → p i * (max (C i j) 0 / C i i) ≤ p j := by
  have nn (i j) : 0 ≤ edge E C i j := by
    unfold edge
    split
    · exact div_nonneg (le_max_right _ _) (diag i).le
    · exact le_rfl
  obtain ⟨p,hp,bound⟩ := exists_potential (edge E C) nn cycles
  exact ⟨p,hp,fun i j h => by simpa only [edge,ite_eq_left h] using bound i j⟩

end
end Maths.SixSpeciesClassification.MultiGainWeights
