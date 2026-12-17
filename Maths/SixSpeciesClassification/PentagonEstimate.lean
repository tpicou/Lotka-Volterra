import Maths.SixSpeciesClassification.CondensedRingProduct
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Two cofactor comparisons for a ring of five ordered vertices. They
control a mixed term in the product of sums, using the diagonal term at
edge zero and the complementary minors at the other four edges. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Matrix
noncomputable section

/-- Two distinct terms in a product of positive binomials. Separate them
at a position where the second term uses the other summand. -/
theorem mixed_ring_products_lt {R : Type*} [Fintype R] [Nontrivial R]
    (u v w : R → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 < w i) (small : ∀ i, w i < u i + v i) (i : R) (hit : w i = v i) :
    (∏ t, u t) + (∏ t, w t) < ∏ t, (u t + v t) := by
  classical
  obtain ⟨j,ne⟩ := exists_ne i
  have rest : (Finset.univ.erase i).Nonempty :=
    ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
  have lu : (∏ t ∈ Finset.univ.erase i, u t) <
      ∏ t ∈ Finset.univ.erase i, (u t + v t) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun t _ => hu t) (fun t _ => lt_add_of_pos_right _ (hv t)) rest
  have lw : (∏ t ∈ Finset.univ.erase i, w t) <
      ∏ t ∈ Finset.univ.erase i, (u t + v t) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun t _ => hw t) (fun t _ => small t) rest
  rw [← Finset.mul_prod_erase _ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ w (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun t => u t + v t) (Finset.mem_univ i),hit,add_mul]
  exact add_lt_add (mul_lt_mul_of_pos_left lu (hu i)) (mul_lt_mul_of_pos_left lw (hv i))

/-- In inverse coordinates, `a` is the diagonal, `b` the forward entries
and `δ` the principal two-by-two determinants on successive pairs. -/
theorem pentagon_strict (a b δ : Fin 5 → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hδ : ∀ i, 0 < δ i)
    (left : (∏ i, b i) ≤ (∏ i, a i) + a 0 * δ 1 * δ 3)
    (right : (∏ i, b i) ≤ (∏ i, a i) + a 1 * δ 2 * δ 4) :
    (∏ i, (b i)^2) <
      ∏ i, (Real.sqrt (a i * a (finRotate 5 i)) + Real.sqrt (δ i))^2 := by
  let u i := Real.sqrt (a i * a (finRotate 5 i))
  let v i := Real.sqrt (δ i)
  let w (i : Fin 5) := if i = 0 then u i else v i
  have hu (i) : 0 < u i := Real.sqrt_pos.mpr (mul_pos (ha i) (ha _))
  have hv (i) : 0 < v i := Real.sqrt_pos.mpr (hδ i)
  have hw (i) : 0 < w i := by
    unfold w
    split
    · exact hu i
    · exact hv i
  have small (i) : w i < u i + v i := by
    unfold w
    split
    · exact lt_add_of_pos_right _ (hv i)
    · exact lt_add_of_pos_left _ (hu i)
  have usq (i) : (u i)^2 = a i * a (finRotate 5 i) := Real.sq_sqrt (mul_pos (ha i) (ha _)).le
  have vsq (i) : (v i)^2 = δ i := Real.sq_sqrt (hδ i).le
  have diag : (∏ i, u i) = ∏ i, a i := by
    apply (sq_eq_sq₀ (Finset.prod_nonneg fun i _ => (hu i).le)
      (Finset.prod_nonneg fun i _ => (ha i).le)).mp
    rw [← Finset.prod_pow]
    simp_rw [usq,Finset.prod_mul_distrib,Equiv.prod_comp (finRotate 5),sq]
  have mixed : (∏ i, w i)^2 = (a 0 * δ 1 * δ 3) * (a 1 * δ 2 * δ 4) := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    change (u 0 * (v 1 * (v 2 * (v 3 * v 4))))^2 = _
    simp only [mul_pow,vsq,show (u 0)^2 = a 0 * a 1 from usq 0]
    ring
  have bound : (∏ i, b i) ≤ (∏ i, u i) + ∏ i, w i := by
    rw [diag]
    by_contra! bad
    have l : (∏ i, w i) < a 0 * δ 1 * δ 3 := by linarith only [bad,left]
    have r : (∏ i, w i) < a 1 * δ 2 * δ 4 := by linarith only [bad,right]
    have pos : 0 < ∏ i, w i := Finset.prod_pos fun i _ => hw i
    rw [sq] at mixed
    exact mixed.not_lt ((mul_lt_mul_of_pos_right l pos).trans (mul_lt_mul_of_pos_left r (pos.trans l)))
  have strict := bound.trans_lt (mixed_ring_products_lt u v w hu hv hw small 1 rfl)
  rw [Finset.prod_pow,Finset.prod_pow]
  exact pow_lt_pow_left₀ strict (Finset.prod_nonneg (fun i _ => (hb i).le)) (by decide)

/-- Principal positivity and the two pentagon majorants suffice for the
strict inverse ring estimate. Crossing signs are used only inside `strict`. -/
theorem pentagon_estimate {n : ℕ} (A : PrincipalGrowth.Square n)
    (principal : PrincipalGrowth.PrincipalPositive n A)
    (row : Fin 5 ↪ Fin n) (major : Fin 5 → ℝ)
    (upper : ∀ t, A.adjugate (row t) (row (finRotate 5 t)) ≤ major t)
    (left : (∏ t, major t) ≤ (∏ t, A.adjugate (row t) (row t)) +
      A.det^2 * A.adjugate (row 0) (row 0) * deletePair A (row 1) (row 2) * deletePair A (row 3) (row 4))
    (right : (∏ t, major t) ≤ (∏ t, A.adjugate (row t) (row t)) +
      A.det^2 * A.adjugate (row 1) (row 1) * deletePair A (row 2) (row 3) * deletePair A (row 4) (row 0)) :
    RingEstimate row (finRotate 5) (fun i j => A⁻¹ i j) := by
  let a (i : Fin 5) := A⁻¹ (row i) (row i)
  let b (i : Fin 5) := A⁻¹ (row i) (row (finRotate 5 i))
  let δ (i : Fin 5) := a i * a (finRotate 5 i) - b i * A⁻¹ (row (finRotate 5 i)) (row i)
  have pos : 0 < A.det := PrincipalRestriction.det_submatrix_pos A principal id Function.injective_id
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr pos.ne'
  have diag (i) : 0 < a i := by
    have hd : 0 < A.adjugate (row i) (row i) := by
      rw [PrincipalExtension.adjugate_diag_subtype]
      exact PrincipalRestriction.det_submatrix_pos A principal _ Subtype.val_injective
    rw [adjugate_entry A unit] at hd
    exact pos_of_mul_pos_right hd pos.le
  have moves : ∀ i, i ≠ finRotate 5 i := by decide
  have jacobi (i) : δ i * A.det = deletePair A (row i) (row (finRotate 5 i)) :=
    inverse_pair_det A unit (row.injective.ne (moves i))
  have pair (i) : 0 < δ i := by
    apply pos_of_mul_pos_left _ pos.le
    rw [jacobi]
    exact PrincipalRestriction.det_submatrix_pos A principal
      (fun k : {k // ¬ (k = row i ∨ k = row (finRotate 5 i))} => k.val) Subtype.val_injective
  refine ⟨diag,fun i => (pair i).le,?_⟩
  intro hb
  have scale (f : Fin 5 → ℝ) : (∏ i, A.det * f i) = A.det^5 * ∏ i, f i := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have gain : A.det^5 * (∏ i, b i) ≤ ∏ i, major i := by
    rw [← scale]
    refine Finset.prod_le_prod₀ (fun i _ => (mul_pos pos (hb i)).le) ?_
    intro i _
    unfold b
    rw [← adjugate_entry A unit]
    exact upper i
  have total : (∏ i, A.adjugate (row i) (row i)) = A.det^5 * ∏ i, a i := by
    rw [← scale]
    exact Finset.prod_congr rfl fun i _ => adjugate_entry A unit _ _
  have normalize (i j k : Fin 5)
      (h : (∏ t, major t) ≤ (∏ t, A.adjugate (row t) (row t)) +
        A.det^2 * A.adjugate (row i) (row i) * deletePair A (row j) (row (finRotate 5 j)) *
          deletePair A (row k) (row (finRotate 5 k))) :
      (∏ t, b t) ≤ (∏ t, a t) + a i * δ j * δ k := by
    have eq : A.det^5 * (a i * δ j * δ k) =
        A.det^2 * A.adjugate (row i) (row i) * deletePair A (row j) (row (finRotate 5 j)) *
          deletePair A (row k) (row (finRotate 5 k)) := by
      rw [← jacobi j,← jacobi k,adjugate_entry A unit]
      unfold a
      ring
    apply (mul_le_mul_iff_right₀ (pow_pos pos 5)).mp
    rw [mul_add,← total,eq]
    exact gain.trans h
  exact pentagon_strict a b δ diag hb pair (normalize 0 1 3 left) (normalize 1 2 4 right)

end
end Maths.SixSpeciesClassification.CondensedReturns
