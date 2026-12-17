import Maths.SixSpeciesClassification.TwoLossDeletion

/-! Nonnegative multipliers on two absent source species. Ordinary
edge inequalities may be weak. The joint gain is bounded using both
one-species deletions of the original matrix. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open Matrix
noncomputable section

private theorem scalar_column {a b c d p q u v : ℝ} (det : 0 < a*d-b*c)
    (first : u*a + v*c = p) (second : u*b + v*d = q) (x y : ℝ) :
    u*x + v*y = p * ((d*x - b*y)/(a*d - b*c)) + q * ((a*y - c*x)/(d*a - c*b)) := by
  rw [← first,← second,show d*a - c*b = a*d - b*c by ring,
    ← mul_div_assoc,← mul_div_assoc,← add_div,eq_div_iff det.ne']
  ring

private theorem weights_of_weak {a b c d p q : ℝ} (det : 0 < a*d-b*c)
    (hp : 0 < p) (left : c*q ≤ d*p) (right : b*p ≤ a*q) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ (0 < u ∨ 0 < v) ∧
      u*a + v*c = p ∧ u*b + v*d = q := by
  let u := (d*p-c*q)/(a*d-b*c)
  let v := (a*q-b*p)/(a*d-b*c)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr left) det.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr right) det.le
  have first : u*a + v*c = p := by
    unfold u v
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff det.ne']
    ring
  refine ⟨u,v,hu,hv,?_,first,?_⟩
  · rcases hu.eq_or_lt with h | h
    · rcases hv.eq_or_lt with g | g
      · rw [← h,← g,zero_mul,zero_mul,add_zero] at first
        exact (hp.ne first).elim
      · exact .inr g
    · exact .inl h
  · unfold u v
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff det.ne']
    ring

variable {n : ℕ} (M : PrincipalGrowth.Square n) (principal : PrincipalGrowth.PrincipalPositive n M)

include principal in
/-- The signed coefficient formula before replacing numerators by positive
parts. Both cofactors are divided by the same complementary minor. -/
theorem two_source_coefficient (i j k : Fin n) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    {u v p q : ℝ} (first : u*M⁻¹ i i + v*M⁻¹ j i = p)
    (second : u*M⁻¹ i j + v*M⁻¹ j j = q) :
    u*M⁻¹ i k + v*M⁻¹ j k =
      (p * (deleted M j).adjugate ⟨i,ij⟩ ⟨k,kj⟩ +
       q * (deleted M i).adjugate ⟨j,ij.symm⟩ ⟨k,ki⟩) / deletePair M i j := by
  rw [scalar_column (inverse_pair_pos M principal ij) first second,
    deleted_ratio M principal i j k ij kj,deleted_ratio M principal j i k ij.symm ki,
    deletePair_swap M (isUnit_iff_ne_zero.mpr (det_pos M principal).ne') ij,
    ← mul_div_assoc,← mul_div_assoc,← add_div]

include principal in
theorem column_le_gains (i j k : Fin n) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    {u v p q : ℝ} (first : u*M⁻¹ i i + v*M⁻¹ j i = p)
    (second : u*M⁻¹ i j + v*M⁻¹ j j = q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    u*M⁻¹ i k + v*M⁻¹ j k ≤
      deletedGain M i j k ij kj * p + deletedGain M j i k ij.symm ki * q := by
  rw [scalar_column (inverse_pair_pos M principal ij) first second,
    mul_comm (deletedGain M i j k ij kj),mul_comm (deletedGain M j i k ij.symm ki)]
  exact add_le_add (mul_le_mul_of_nonneg_left (ratio_le_deletedGain M principal i j k ij kj) hp)
    (mul_le_mul_of_nonneg_left (ratio_le_deletedGain M principal j i k ij.symm ki) hq)

private theorem cross_le {a b p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p)
    (bound : p * (max b 0 / a) ≤ q) : b*p ≤ a*q := by
  rw [← mul_div_assoc,div_le_iff₀ ha] at bound
  rw [mul_comm b,mul_comm a]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hp).trans bound

include principal in
/-- The vector is ready for one group in `grouped_dual_excludes`. Its
positive entries can occur only at i and j, the two source coefficients
agree exactly, and the gain coefficient is strictly below its price. -/
theorem two_source_weights (i j k : Fin n) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (forward : p * (max (M⁻¹ i j) 0 / M⁻¹ i i) ≤ q)
    (backward : q * (max (M⁻¹ j i) 0 / M⁻¹ j j) ≤ p)
    (joint : deletedGain M i j k ij kj * p + deletedGain M j i k ij.symm ki * q < r) :
    ∃ w : Fin n → ℝ, (∀ t, 0 ≤ w t) ∧ (∃ t, 0 < w t) ∧
      (∀ t, 0 < w t → t = i ∨ t = j) ∧
      (∑ t, w t * M⁻¹ t i) = p ∧ (∑ t, w t * M⁻¹ t j) = q ∧
      (∑ t, w t * M⁻¹ t k) < r := by
  obtain ⟨u,v,hu,hv,positive,first,second⟩ :=
    weights_of_weak (inverse_pair_pos M principal ij) hp
      (cross_le (diag_pos M principal j) hq.le backward)
      (cross_le (diag_pos M principal i) hp.le forward)
  let w (t : Fin n) := (if t = i then u else 0) + (if t = j then v else 0)
  have at_col (s : Fin n) : (∑ t, w t * M⁻¹ t s) = u*M⁻¹ i s + v*M⁻¹ j s := by
    simp [w,add_mul,ite_mul,Finset.sum_add_distrib]
  refine ⟨w,?_,?_,?_,(at_col i).trans first,(at_col j).trans second,?_⟩
  · intro t
    unfold w
    split_ifs <;> positivity
  · rcases positive with h | h
    · exact ⟨i,by simpa [w,ij] using h⟩
    · exact ⟨j,by simpa [w,ij.symm] using h⟩
  · intro t ht
    by_contra! absent
    simp [w,absent.1,absent.2] at ht
  · rw [at_col]
    exact (column_le_gains M principal i j k ij ki kj first second hp.le hq.le).trans_lt joint

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``deleted_adjugate, ``deleted_ratio, ``two_source_coefficient, ``two_source_weights] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
