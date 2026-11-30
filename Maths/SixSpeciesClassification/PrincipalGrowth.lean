import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Maths.SixSpeciesClassification.SchurCycle

/-! The P-matrix sign implication for finite mixtures of invasion vectors. -/
namespace Maths.SixSpeciesClassification.PrincipalGrowth
open Matrix
open scoped Matrix
noncomputable section

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The full determinant and the determinants obtained by every sequence of
simultaneous row-and-column deletions are strictly positive. -/
def PrincipalPositive : (n : ℕ) → Square n → Prop
  | 0, _ => True
  | n+1, A => 0 < A.det ∧ ∀ i : Fin (n+1), PrincipalPositive n (A.submatrix i.succAbove i.succAbove)

private def bump {n : ℕ} (A : Square n) (i : Fin n) (u : ℝ) : Square n :=
  fun j k => A j k + if j = i ∧ k = i then u else 0

private theorem det_bump {n : ℕ} (A : Square (n+1)) (i : Fin (n+1)) (u : ℝ) :
    (bump A i u).det = A.det + u*(A.submatrix i.succAbove i.succAbove).det := by
  have minor (j : Fin (n+1)) :
      (bump A i u).submatrix i.succAbove j.succAbove = A.submatrix i.succAbove j.succAbove := by
    ext k l
    simp [submatrix_apply, bump, Fin.succAbove_ne]
  have sign : (-1:ℝ)^((i:ℕ)+i) = 1 := by rw [← two_mul, pow_mul]; norm_num
  rw [det_succ_row (bump A i u) i, det_succ_row A i]
  simp_rw [minor, bump, mul_add, add_mul]
  rw [Finset.sum_add_distrib]
  simp [mul_ite, ite_mul, sign]

/-- Adding any nonnegative diagonal preserves strict positivity of the
determinant. The proof expands one modified diagonal entry at a time. -/
theorem det_add_diagonal_pos {n : ℕ} (A : Square n) (hA : PrincipalPositive n A)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) : 0 < (A+diagonal d).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    let part := fun (s : Finset (Fin (n+1))) (j : Fin (n+1)) => if j ∈ s then d j else 0
    have all (s : Finset (Fin (n+1))) : 0 < (A+diagonal (part s)).det := by
      induction s using Finset.induction_on with
      | empty => simpa [part] using hA.1
      | @insert i s hi hs =>
        have eq : A+diagonal (part (insert i s)) = bump (A+diagonal (part s)) i (d i) := by
          ext j k
          by_cases h : j=k
          · subst k
            by_cases e : j=i <;> simp [bump, part, Matrix.add_apply, diagonal, *]
          · simp [bump, part, Matrix.add_apply, diagonal, h, show ¬(j=i ∧ k=i) from
                fun z => h (z.1.trans z.2.symm)]
        have subeq : (A+diagonal (part s)).submatrix i.succAbove i.succAbove =
            A.submatrix i.succAbove i.succAbove + diagonal (fun j => part s (i.succAbove j)) := by
          ext j k
          by_cases h : j=k
          · subst k
            simp
          · simp [submatrix_apply, diagonal, h]
        rw [eq, det_bump, subeq]
        have hp := ih _ (hA.2 i) (fun j => part s (i.succAbove j))
          (fun j => by dsimp [part]; split <;> simp_all)
        exact add_pos_of_pos_of_nonneg hs (mul_nonneg (hd i) hp.le)
    simpa [part] using all Finset.univ

/-- A P-matrix sends a strictly positive vector to a vector having at least
one strictly positive entry. This is the separation step in the portfolio
criterion, applied to its nonempty active principal block. -/
theorem positive_growth {n : ℕ} (A : Square (n+1)) (hA : PrincipalPositive (n+1) A)
    (x : Fin (n+1) → ℝ) (hx : ∀ i, 0 < x i) : ∃ i, 0 < (A *ᵥ x) i := by
  by_contra! h
  let d := fun i => -(A *ᵥ x) i/x i
  have hd : ∀ i, 0 ≤ d i := fun i => div_nonneg (neg_nonneg.mpr (h i)) (hx i).le
  have hp := det_add_diagonal_pos A hA d hd
  have hz : (A+diagonal d) *ᵥ x = 0 := by
    ext i
    simp only [add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.zero_apply, d]
    field_simp [(hx i).ne']
    ring
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp.ne'))
  have he : x = 0 := hinj (hz.trans (Matrix.mulVec_zero _).symm)
  exact (hx 0).ne' (congrFun he 0)

/-- The P-matrix sign property for every nonzero real vector. Deleting its zero
coordinates retains a principal submatrix with the same positive-minor property. -/
theorem sign_of_nonzero {n : ℕ} (A : Square n) (hA : PrincipalPositive n A)
    (x : Fin n → ℝ) (hx : x ≠ 0) : ∃ i, 0 < x i * (A *ᵥ x) i := by
  induction n with
  | zero => exact False.elim (hx (Subsingleton.elim _ _))
  | succ n ih =>
    by_cases hz : ∃ i, x i = 0
    · obtain ⟨i, hi⟩ := hz
      let y : Fin n → ℝ := fun j => x (i.succAbove j)
      have hy : y ≠ 0 := by
        intro h
        apply hx
        funext j
        by_cases hji : j = i
        · simpa [hji] using hi
        · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
          exact congrFun h k
      obtain ⟨j,hj⟩ := ih _ (hA.2 i) y hy
      refine ⟨i.succAbove j, ?_⟩
      have same : ((A.submatrix i.succAbove i.succAbove) *ᵥ y) j = (A *ᵥ x) (i.succAbove j) := by
        change (∑ k, A (i.succAbove j) (i.succAbove k) * x (i.succAbove k)) =
          ∑ k, A (i.succAbove j) k * x k
        conv_rhs => rw [Fin.sum_univ_succAbove _ i]
        simp [hi]
      simpa only [same,y] using hj
    · have hne (i) : x i ≠ 0 := fun e => hz ⟨i,e⟩
      by_contra! h
      let d := fun i => -(A *ᵥ x) i / x i
      have hd (i) : 0 ≤ d i := by
        have hn : 0 ≤ -(A *ᵥ x) i * x i := by nlinarith [h i]
        calc
          0 ≤ (-(A *ᵥ x) i * x i) / (x i)^2 := div_nonneg hn (sq_nonneg _)
          _ = d i := by dsimp [d]; field_simp [hne i]
      have hp := det_add_diagonal_pos A hA d hd
      have he : (A + diagonal d) *ᵥ x = 0 := by
        ext i
        simp only [add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.zero_apply, d]
        field_simp [hne i]
        ring
      have inj := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp.ne'))
      exact hx (inj (he.trans (Matrix.mulVec_zero _).symm))

/-- A face with positive principal minors has at most one saturated equilibrium.
The coordinates and their complementary slacks may vanish. -/
theorem saturated_unique {n : ℕ} (A : Square n) (hA : PrincipalPositive n A)
    (r x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hax : ∀ i, r i ≤ (A *ᵥ x) i) (hay : ∀ i, r i ≤ (A *ᵥ y) i)
    (hcx : ∀ i, x i * ((A *ᵥ x) i - r i) = 0)
    (hcy : ∀ i, y i * ((A *ᵥ y) i - r i) = 0) : x = y := by
  by_contra h
  obtain ⟨i,hi⟩ := sign_of_nonzero A hA (x-y) (sub_ne_zero.mpr h)
  simp only [mulVec_sub, Pi.sub_apply] at hi
  nlinarith [hcx i, hcy i, mul_nonneg (hx i) (sub_nonneg.mpr (hay i)),
    mul_nonneg (hy i) (sub_nonneg.mpr (hax i))]

end
end Maths.SixSpeciesClassification.PrincipalGrowth
