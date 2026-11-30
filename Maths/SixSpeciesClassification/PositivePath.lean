import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-! Inverse-row weights, abundance differences and Schur invasion rates for the signed-path test. -/
namespace Maths.SixSpeciesClassification.PositivePath
open Matrix
open scoped Matrix

/-- The inverse row turns weighted growth into a single abundance difference. -/
theorem inverse_row_growth {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (hM : IsUnit M.det) (c : I) (z x : I → ℝ) :
    dotProduct (M⁻¹ c) (M *ᵥ (z-x)) = z c - x c := by
  change (M⁻¹ *ᵥ (M *ᵥ (z-x))) c = (z-x) c
  rw [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]

/-- For a resident output species, the signed Cramer coefficients checked in
the finite computation give a strict abundance deficit on the face. The
resident and missing columns can have arbitrary finite index types. -/
theorem resident_abundance_lt {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K]
    (B : Matrix J J ℝ) (C : Matrix J K ℝ) (hB : IsUnit B.det) (c : J)
    (z y : J → ℝ) (missing : K → ℝ) (hz : ∀ k, 0 < missing k)
    (resident : B *ᵥ (z-y) = -(C *ᵥ missing))
    (hweak : ∀ k, (B⁻¹ * C) c k ≤ 0) (hstrict : ∃ k, (B⁻¹ * C) c k < 0) :
    y c < z c := by
  have eqn := congrArg (fun v => B⁻¹ *ᵥ v) resident
  simp only [mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec] at eqn
  have hneg : (∑ k, (B⁻¹ * C) c k * missing k) < 0 := by
    obtain ⟨k, hk⟩ := hstrict
    exact Finset.sum_neg' (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hweak i) (hz i).le)
      ⟨k, Finset.mem_univ _, mul_neg_of_neg_of_pos hk (hz k)⟩
  exact sub_pos.mp ((congrFun eqn c).trans_gt (neg_pos.mpr hneg))

/-- The opposite signs in the mixed minors give a strict abundance surplus. -/
theorem resident_abundance_gt {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K]
    (B : Matrix J J ℝ) (C : Matrix J K ℝ) (hB : IsUnit B.det) (c : J)
    (z y : J → ℝ) (missing : K → ℝ) (hz : ∀ k, 0 < missing k)
    (resident : B *ᵥ (z-y) = -(C *ᵥ missing))
    (hweak : ∀ k, 0 ≤ (B⁻¹ * C) c k) (hstrict : ∃ k, 0 < (B⁻¹ * C) c k) :
    z c < y c := by
  apply resident_abundance_lt B (-C) hB c y z missing hz
  · rw [← neg_sub z y, mulVec_neg, resident, neg_mulVec]
  · simpa only [Matrix.mul_neg, Matrix.neg_apply, neg_nonpos] using hweak
  · simpa only [Matrix.mul_neg, Matrix.neg_apply, neg_lt_zero] using hstrict

/-- The resident equilibrium equations and the nonnegative Schur row give
strict invasion of an absent output species. -/
theorem missing_invasion_pos {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K]
    (B : Matrix J J ℝ) (N : Matrix J K ℝ) (C : Matrix K J ℝ) (D : Matrix K K ℝ)
    (hB : IsUnit B.det) (c : K) (z y : J → ℝ) (missing : K → ℝ)
    (hz : ∀ k, 0 < missing k) (resident : B *ᵥ (z-y) = -(N *ᵥ missing))
    (hweak : ∀ k, 0 ≤ (D - C*(B⁻¹*N)) c k) (hdiag : 0 < (D - C*(B⁻¹*N)) c c) :
    0 < (C *ᵥ (z-y) + D *ᵥ missing) c := by
  have eqn := congrArg (fun v => B⁻¹ *ᵥ v) resident
  simp only [mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec] at eqn
  have growth : C *ᵥ (z-y) + D *ᵥ missing = (D - C*(B⁻¹*N)) *ᵥ missing := by
    rw [eqn, mulVec_neg, mulVec_mulVec, sub_mulVec, sub_eq_add_neg, add_comm]
  rw [growth]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hweak k) (hz k).le)
    ⟨c, Finset.mem_univ _, mul_pos hdiag (hz c)⟩

/-- The masks use bit `6*i+j` for the arrow from source `i` to recipient `j`.
Only off-diagonal arrows are included. -/
def seventeenArrow (i j : Fin 6) : Int :=
  if (0x3af000000 : Nat).testBit (6*i.val+j.val) then -1
  else if (0x7ef9a2810 : Nat).testBit (6*i.val+j.val) then 1 else 0

/-- Every continuation using unvisited vertices has positive product whenever
it stops at species 4. Each recursive step chooses one nonzero arrow. -/
def positiveEndings : Nat → Fin 6 → List (Fin 6) → Int → Prop
  | 0, i, _, product => i = 4 → 0 < product
  | n+1, i, used, product => (i = 4 → 0 < product) ∧ ∀ j : Fin 6,
      j ∉ used → seventeenArrow i j ≠ 0 →
        positiveEndings n j (j::used) (product * seventeenArrow i j)

instance endingsDecidable (n : Nat) (i : Fin 6) (used : List (Fin 6)) (product : Int) :
    Decidable (positiveEndings n i used product) := by
  induction n generalizing i used product with
  | zero => unfold positiveEndings; infer_instance
  | succ n ih =>
    unfold positiveEndings
    letI := ih
    infer_instance

/-- A simple path in six vertices has at most five arrows. The signed
seventeen-interaction representative satisfies the endpoint test at 4. -/
theorem seventeen_positive_endings : ∀ i : Fin 6, positiveEndings 5 i [i] 1 := by decide

/-- The five other species reach 4 directly or through 5. -/
theorem seventeen_reaches : ∀ i : Fin 6, i = 4 ∨ seventeenArrow i 4 = 1 ∨
    (seventeenArrow i 5 = 1 ∧ seventeenArrow 5 4 = 1) := by decide

/-- Close a simple prefix to its starting vertex, or extend it by one unused
vertex. At every available closing edge the total inhibitor count must be one. -/
def cycleEndings (start : Fin 6) : Nat → Fin 6 → List (Fin 6) → Nat → Prop
  | 0, i, _, count => seventeenArrow i start ≠ 0 →
      count + (if seventeenArrow i start < 0 then 1 else 0) = 1
  | n+1, i, used, count =>
      (seventeenArrow i start ≠ 0 →
        count + (if seventeenArrow i start < 0 then 1 else 0) = 1) ∧
      ∀ j : Fin 6, j ∉ used → seventeenArrow i j ≠ 0 →
        cycleEndings start n j (j::used) (count + if seventeenArrow i j < 0 then 1 else 0)

instance cycleEndingsDecidable (start : Fin 6) (n : Nat) (i : Fin 6)
    (used : List (Fin 6)) (count : Nat) : Decidable (cycleEndings start n i used count) := by
  induction n generalizing i used count with
  | zero => unfold cycleEndings; infer_instance
  | succ n ih =>
    unfold cycleEndings
    letI := ih
    infer_instance

theorem seventeen_cycles : ∀ i : Fin 6, cycleEndings i 5 i [i] 0 := by decide

end Maths.SixSpeciesClassification.PositivePath
