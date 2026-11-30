import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Push

/-! A finite, strictly separating multiplier certificate for moment inequalities. -/
namespace Maths.SixSpeciesClassification.Farkas

open Matrix
noncomputable section

/-- Exact row multipliers refute a nonnegative moment solution if the
separating sum is strict on either the row side or the column side. -/
theorem strict_certificate {I K : Type*} [Fintype I] [Fintype K]
    (A : I → K → ℝ) (u : I → ℝ) (x : K → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hx : ∀ k, 0 ≤ x k)
    (hr : ∀ i, 0 ≤ ∑ k, A i k * x k) (hc : ∀ k, (∑ i, u i * A i k) ≤ 0)
    (hstrict : (∃ i, 0 < u i ∧ 0 < ∑ k, A i k * x k) ∨
      (∃ k, 0 < x k ∧ (∑ i, u i * A i k) < 0)) : False := by
  have balance : (∑ i, u i * ∑ k, A i k * x k) = ∑ k, (∑ i, u i * A i k) * x k := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have row (i : I) := mul_nonneg (hu i) (hr i)
  have col (k : K) := mul_nonpos_of_nonpos_of_nonneg (hc k) (hx k)
  rcases hstrict with ⟨i, hp, hq⟩ | ⟨k, hp, hq⟩
  · have h := Finset.sum_pos' (s := Finset.univ) (fun j _ => row j)
      ⟨i, Finset.mem_univ _, mul_pos hp hq⟩
    rw [balance] at h
    exact (not_lt_of_ge (Finset.sum_nonpos (fun j _ => col j))) h
  · have h := Finset.sum_neg' (s := Finset.univ) (fun j _ => col j)
      ⟨k, Finset.mem_univ _, mul_neg_of_neg_of_pos hq hp⟩
    rw [←balance] at h
    exact (not_lt_of_ge (Finset.sum_nonneg (fun j _ => row j))) h

/-- Attach the invasion column for one support to the common minor columns. -/
private def bordered {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℝ)
    (v : Fin (n+1) → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i => Fin.cases (v i) (B i)

/-- The cofactor of the variable first column depends only on the fixed columns. -/
def cofactor {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℝ) (i : Fin (n+1)) : ℝ :=
  (-1) ^ (i : ℕ) * (B.submatrix i.succAbove id).det

/-- The signed determinant of one invasion column and the fixed columns. -/
def borderDet {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℝ) (v : Fin (n+1) → ℝ) : ℝ :=
  (bordered B v).det

theorem borderDet_eq {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℝ) (v : Fin (n+1) → ℝ) :
    borderDet B v = ∑ i, cofactor B i * v i := by
  rw [borderDet, Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  have he : (bordered B v).submatrix i.succAbove Fin.succ = B.submatrix i.succAbove id := by
    ext j k
    simp [Matrix.submatrix_apply, bordered]
  rw [he]
  simp [bordered, cofactor, mul_right_comm]

/-- The signed maximal minors of a tall matrix annihilate each of its columns.
Duplicating a column makes the bordered determinant vanish. -/
theorem cofactor_column_zero {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℝ) (j : Fin n) :
    ∑ i, cofactor B i * B i j = 0 := by
  rw [← borderDet_eq]
  unfold borderDet
  apply det_zero_of_column_eq j.succ_ne_zero
  intro i
  rfl

/-- The coordinates of the image of a rectangular real matrix obey the
oriented maximal-minor relation, for any vector and either orientation. -/
theorem oriented_image_relation {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℝ)
    (x : Fin n → ℝ) (orientation : ℝ) :
    ∑ i, (orientation * cofactor B i) * (B *ᵥ x) i = 0 := by
  have balance : (∑ i, cofactor B i * (B *ᵥ x) i) =
      ∑ j, (∑ i, cofactor B i * B i j) * x j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, balance, cofactor_column_zero,
    zero_mul, Finset.sum_const_zero, mul_zero]

/-- A putative sign assignment with at least one strict summand of one sign
and all remaining summands weakly of that sign cannot be realized. -/
theorem impossible_oriented_image {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℝ)
    (x : Fin n → ℝ) (orientation : ℝ)
    (weak : ∀ i, 0 ≤ (orientation * cofactor B i) * (B *ᵥ x) i)
    (strict : ∃ i, 0 < (orientation * cofactor B i) * (B *ᵥ x) i) : False := by
  obtain ⟨i, hi⟩ := strict
  have h := Finset.sum_pos' (s := Finset.univ) (fun j _ => weak j)
    ⟨i, Finset.mem_univ _, hi⟩
  rw [oriented_image_relation] at h
  exact (lt_irrefl _ h)


/-- Observing either an abundance or its affine per-capita growth uses a row
of the identity or a row of the interaction matrix. -/
def observationRow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin n ⊕ Fin n → Fin n → ℝ
  | .inl i => (1 : Matrix (Fin n) (Fin n) ℝ) i
  | .inr i => A i

def observation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r x : Fin n → ℝ) :
    Fin n ⊕ Fin n → ℝ
  | .inl i => x i
  | .inr i => r i + (A *ᵥ x) i

/-- For two population vectors under the same coefficients every choice of
n+1 abundance/growth comparisons satisfies its actual maximal-minor relation. -/
theorem observation_difference_relation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r x y : Fin n → ℝ) (pick : Fin (n+1) → Fin n ⊕ Fin n) (orientation : ℝ) :
    ∑ i, (orientation * cofactor (fun k => observationRow A (pick k)) i) *
      (observation A r x (pick i) - observation A r y (pick i)) = 0 := by
  let B : Matrix (Fin (n+1)) (Fin n) ℝ := fun k => observationRow A (pick k)
  have h (i : Fin (n+1)) : observation A r x (pick i) - observation A r y (pick i) =
      (B *ᵥ (x-y)) i := by
    cases e : pick i with
    | inl j =>
      change x j - y j = dotProduct (B i) (x-y)
      have row : B i = (1 : Matrix (Fin n) (Fin n) ℝ) j := by simp [B, e, observationRow]
      rw [row]
      change (x-y) j = ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (x-y)) j
      rw [Matrix.one_mulVec]
    | inr j =>
      change r j + (A *ᵥ x) j - (r j + (A *ᵥ y) j) = dotProduct (B i) (x-y)
      have row : B i = A j := by simp [B, e, observationRow]
      rw [row]
      change _ = (A *ᵥ (x-y)) j
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      simp [add_sub_add_left_eq_sub]
  simp_rw [h]
  exact oriented_image_relation B (x-y) orientation


/-- A common orientation with nonnegative cofactors and nonnegative border
determinants, including one strict determinant at a positive-weight support,
forces positive average invasion for at least one selected species. -/
theorem cofactor_growth {K : Type*} [Fintype K] {n : ℕ}
    (B : Matrix (Fin (n+1)) (Fin n) ℝ) (v : K → Fin (n+1) → ℝ)
    (a : ℝ) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hp : ∀ i, 0 ≤ a * cofactor B i) (hd : ∀ k, 0 ≤ a * borderDet B (v k))
    (hs : ∃ k, 0 < w k ∧ 0 < a * borderDet B (v k)) :
    ∃ i, 0 < ∑ k, v k i * w k := by
  have lap (k : K) : (∑ i, (a * cofactor B i) * (-v k i)) = -(a * borderDet B (v k)) := by
    rw [borderDet_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp [mul_assoc]
  by_contra! h
  apply strict_certificate (fun i k => -v k i) (fun i => a * cofactor B i) w hp hw
  · intro i
    simpa only [neg_mul, Finset.sum_neg_distrib, neg_nonneg] using h i
  · intro k
    rw [lap]
    exact neg_nonpos.mpr (hd k)
  · obtain ⟨k, hk, hstrict⟩ := hs
    exact Or.inr ⟨k, hk, (lap k).trans_lt (neg_lt_zero.mpr hstrict)⟩

end
end Maths.SixSpeciesClassification.Farkas
