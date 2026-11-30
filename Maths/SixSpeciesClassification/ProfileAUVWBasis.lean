import Maths.SixSpeciesClassification.ProfileAUVWPrincipal
import Maths.SixSpeciesClassification.ProfileAFormalFaces

/-! Complementary bases for all formal faces. The column for a resident is the
corresponding column of the negative interaction matrix, and the column for an
absent species is the corresponding unit vector. The same growth vector is the
right-hand side in every basis, including those with infeasible residents. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWBasis
open Matrix PrincipalGrowth ProfileAFormalFaces PositiveEquilibriumNormalization
noncomputable section

def basis {n : ℕ} (A : Square n) (keep : Fin n → Bool) : Square n :=
  fun i j => if keep j then A i j else if i = j then 1 else 0

theorem basis_det_pos {n : ℕ} (A : Square n) (hA : PrincipalPositive n A)
    (keep : Fin n → Bool) : 0 < (basis A keep).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases full : ∀ i, keep i = true
    · have eq : basis A keep = A := by ext i j; simp [basis,full]
      rw [eq]
      exact hA.1
    push Not at full
    obtain ⟨i,hi⟩ := full
    have sub : (basis A keep).submatrix i.succAbove i.succAbove =
        basis (A.submatrix i.succAbove i.succAbove) (keep ∘ i.succAbove) := by
      ext j k
      simp [basis, submatrix, Fin.succAbove_right_injective.eq_iff]
    have column (j) : basis A keep j i = if j = i then 1 else 0 := by simp [basis,hi]
    have parity : (-1:ℝ)^((i:ℕ)+i) = 1 := by rw [← two_mul,pow_mul]; norm_num
    rw [det_succ_column _ i]
    simpa [column,mul_ite,ite_mul,sub,parity] using ih _ (hA.2 i) (keep ∘ i.succAbove)

def coord {n : ℕ} (A : Square n) (r : Fin n → ℝ) (s : Fin n → Bool) :=
  (basis A s)⁻¹ *ᵥ r

theorem equation {n : ℕ} (A : Square n) (hA : PrincipalPositive n A) (r : Fin n → ℝ)
    (s : Fin n → Bool) : basis A s *ᵥ coord A r s = r := by
  rw [coord,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (basis_det_pos A hA s).ne'),
    one_mulVec]

theorem numerator {n : ℕ} (A : Square n) (hA : PrincipalPositive n A) (r : Fin n → ℝ)
    (s : Fin n → Bool) (i : Fin n) :
    (basis A s).det * coord A r s i = (basis A s).cramer r i :=
  congrFun (det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr (basis_det_pos A hA s).ne')) i

theorem exchange {n : ℕ} (A : Square n) (hA : PrincipalPositive n A) (r : Fin n → ℝ)
    (s t : Fin n → Bool) (i : Fin n) :
    (basis A t).det * coord A r t i = ∑ j,
      ((basis A t).updateCol i (fun k => basis A s k j)).det * coord A r s j := by
  rw [numerator A hA r t i]
  conv_lhs => rw [← equation A hA r s]
  change (basis A t).cramer (fun k => ∑ j, basis A s k j * coord A r s j) i = _
  rw [← sum_cramer_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h : (fun k => basis A s k j * coord A r s j) =
      coord A r s j • (fun k => basis A s k j) := by funext k; simp [mul_comm]
  rw [h,map_smul]
  simp [cramer_apply,mul_comm]

theorem erase_numerator {n : ℕ} (A : Square n) (hA : PrincipalPositive n A) (r : Fin n → ℝ)
    (s : Fin n → Bool) (i : Fin n) :
    (basis A s).det * coord A r s i =
      (basis A (Function.update s i false)).det * coord A r (Function.update s i false) i := by
  rw [numerator A hA, numerator A hA, cramer_apply, cramer_apply]
  congr 1
  ext j k
  by_cases eq : k = i
  · subst k
    simp
  · simp [updateCol_ne eq, basis,Function.update_of_ne eq]

def population (B : Square 6) (r : Fin 6 → ℝ) (S : Face) (i : Fin 6) :=
  if i ∈ S then coord (-B) r (fun j => decide (j ∈ S)) i else 0

theorem growth_eq_coord (B : Square 6) (hB : PrincipalPositive 6 (-B)) (r : Fin 6 → ℝ)
    (S : Face) (i : Fin 6) :
    growth B r (population B r S) i =
      if i ∈ S then 0 else coord (-B) r (fun j => decide (j ∈ S)) i := by
  let s := fun j => decide (j ∈ S)
  let z := coord (-B) r s
  let x := population B r S
  have row (i : Fin 6) : r i = -(∑ j, B i j * x j) + (if i ∈ S then 0 else z i) := by
    have e := congrFun (equation (-B) hB r s) i
    change (∑ j, basis (-B) s i j * z j) = r i at e
    rw [← e,← Finset.sum_neg_distrib]
    have terms (j : Fin 6) : basis (-B) s i j * z j =
        -(B i j * x j) + (if j = i then (if j ∈ S then 0 else z j) else 0) := by
      by_cases eq : j = i <;> by_cases hj : j ∈ S <;> simp_all [basis,s,x,population,z,eq_comm]
    simp_rw [terms]
    rw [Finset.sum_add_distrib]
    simp
  change r i + (∑ j, B i j * x j) = _
  rw [row i]
  ring

/-- The resident part of the complementary solution is exactly the formal
population, even when some resident coordinates are infeasible. -/
theorem populations_eq (B : Square 6) (hB : PrincipalPositive 6 (-B)) (r : Fin 6 → ℝ)
    (S : Face) : population B r S = formalFace B r S := by
  apply formalFace_unique_of_det_ne_zero B r S
    (PrincipalRestriction.det_finset_pos (-B) hB S).ne' _ (fun i hi => by simp [population,hi])
  intro i hi
  simp [growth_eq_coord B hB r S i,hi]

theorem formalRate_eq_coord (B : Square 6) (hB : PrincipalPositive 6 (-B)) (r : Fin 6 → ℝ)
    (S : Face) (i : Fin 6) : formalRate B r S i =
      if i ∈ S then 0 else coord (-B) r (fun j => decide (j ∈ S)) i := by
  change growth B r (formalFace B r S) i = _
  rw [← populations_eq B hB r S, growth_eq_coord B hB]

theorem invader_of_subset (B : Square 6) (hB : PrincipalPositive 6 (-B)) (r : Fin 6 → ℝ)
    (S T : Face) (sub : S ⊂ T) (positive : ∀ i ∈ T, 0 < formalFace B r T i) :
    ∃ i ∈ T, i ∉ S ∧ 0 < formalRate B r S i := by
  obtain ⟨j,hjT,hjS⟩ := Finset.exists_of_ssubset sub
  let x := formalFace B r S
  let y := formalFace B r T
  have missing : y - x ≠ 0 := by
    intro h
    have eq := congrFun (sub_eq_zero.mp h) j
    exact (positive j hjT).ne' (eq.trans (formalFace_absent B r S j hjS))
  obtain ⟨i,hi⟩ := sign_of_nonzero (-B) hB _ missing
  change 0 < (y i - x i) * ((-B) *ᵥ (y - x)) i at hi
  have formula : ((-B) *ᵥ (y - x)) i = formalRate B r S i - formalRate B r T i := by
    simp only [mulVec,dotProduct,Matrix.neg_apply,Pi.sub_apply,mul_sub,neg_mul,
      Finset.sum_neg_distrib,Finset.sum_sub_distrib,x,y,formalRate,growth]
    ring
  rw [formula] at hi
  have hiT : i ∈ T := by
    by_contra h
    have hs : i ∉ S := fun e => h (sub.le e)
    rw [show y i = 0 from formalFace_absent B r T i h,
      show x i = 0 from formalFace_absent B r S i hs,sub_zero,zero_mul] at hi
    exact hi.false
  simp only [formalRate_eq_coord B hB r T i,hiT,ite_true,sub_zero] at hi
  have hiS : i ∉ S := by
    intro h
    simp only [formalRate_eq_coord B hB r S i,h,ite_true,mul_zero] at hi
    exact hi.false
  rw [show x i = 0 from formalFace_absent B r S i hiS,sub_zero] at hi
  exact ⟨i,hiT,hiS,(mul_pos_iff_of_pos_left (positive i hiT)).mp hi⟩

end
end Maths.SixSpeciesClassification.ProfileAUVWBasis
