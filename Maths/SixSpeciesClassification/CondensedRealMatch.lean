import Maths.SixSpeciesClassification.CondensedRingMajorant

/-! Real-valued forms of the triangle and quadrangle comparisons.
Template entries use the magnitudes of minus the interaction matrix.
The slot index here is 6 * recipient + source, whereas the catalogue
edge bit remains 6 * source + recipient. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open CondensedFacetRules (pattern)
noncomputable section

def templateMatrix (a b : Nat) (x : Nat → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    if pattern a b i j = 2 then x (6*i.val+j.val)
    else if pattern a b i j = 1 then -x (6*i.val+j.val) else 0

theorem WeakSigns.as_template {a b : Nat} {A : Matrix (Fin 6) (Fin 6) ℝ}
    (h : WeakSigns a b A) :
    ∃ x : Nat → ℝ, (∀ i, 0 ≤ x i) ∧ A = templateMatrix a b x := by
  let x := fun k : Nat => |A (Fin.ofNat 6 (k/6)) (Fin.ofNat 6 k)|
  have slot (i j : Fin 6) : x (6*i.val+j.val) = |A i j| := by
    have first : Fin.ofNat 6 ((6*i.val+j.val)/6) = i := by
      apply Fin.ext
      simp [Fin.ofNat]
      omega
    have second : Fin.ofNat 6 (6*i.val+j.val) = j := by
      apply Fin.ext
      simp [Fin.ofNat]
    unfold x
    rw [first,second]
  refine ⟨x,fun _ => abs_nonneg _,?_⟩
  ext i j
  have hi := h i j
  simp only [templateMatrix,Matrix.of_apply,slot]
  generalize pattern a b i j = s at hi ⊢
  fin_cases s
  · simp [hi.2.2 rfl]
  · simp [abs_of_nonpos (hi.2.1 rfl)]
  · simp [abs_of_nonneg (hi.1 rfl)]

theorem triangle_estimate (A : Matrix (Fin 6) (Fin 6) ℝ)
    (principal : PrincipalGrowth.PrincipalPositive 6 A)
    (row : Fin 3 ↪ Fin 6) (major : Fin 3 → ℝ)
    (upper : ∀ t, A.adjugate (row t) (row (finRotate 3 t)) ≤ major t)
    (prod : (∏ t, major t) ≤ ∏ t, A.adjugate (row t) (row t)) :
    RingEstimate row (finRotate 3) (fun i j => A⁻¹ i j) := by
  have cmp : CofactorComparison A row (finRotate 3) := Or.inl ⟨major,upper,prod⟩
  exact cmp.estimate principal (by decide)

theorem quadrangle_estimate (A : Matrix (Fin 6) (Fin 6) ℝ)
    (principal : PrincipalGrowth.PrincipalPositive 6 A)
    (row : Fin 4 ↪ Fin 6) (major : Fin 4 → ℝ)
    (upper : ∀ t, A.adjugate (row t) (row (finRotate 4 t)) ≤ major t)
    (even : (∏ t, major t) ≤ (∏ t, A.adjugate (row t) (row t)) +
      A.det^2 * deletePair A (row 0) (row 1) * deletePair A (row 2) (row 3))
    (odd : (∏ t, major t) ≤ (∏ t, A.adjugate (row t) (row t)) +
      A.det^2 * deletePair A (row 1) (row 2) * deletePair A (row 3) (row 0)) :
    RingEstimate row (finRotate 4) (fun i j => A⁻¹ i j) := by
  have diag (t) : 0 ≤ A.adjugate (row t) (row t) := by
    rw [PrincipalExtension.adjugate_diag_subtype]
    exact (PrincipalRestriction.det_submatrix_pos A principal _ Subtype.val_injective).le
  have cmp : CofactorComparison A row (finRotate 4) := by
    refine ringCertificate_of_split major diag upper even odd ?_
    simp [Fin.prod_univ_succ]
    ring
  exact cmp.estimate principal (by decide)

end
end Maths.SixSpeciesClassification.CondensedReturns
