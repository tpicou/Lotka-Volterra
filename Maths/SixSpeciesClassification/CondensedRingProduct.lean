import Maths.SixSpeciesClassification.CondensedGroupRing
import Maths.SixSpeciesClassification.PrincipalExtension
import Maths.SixSpeciesClassification.PrincipalRestriction
import Mathlib.LinearAlgebra.Matrix.Block

/-! Convert the two polynomial comparisons used for the condensed rings to the
strict product bound in `PairCycle.circuit_bound`. Positive cofactors along
the oriented ring are needed only when applying the bound. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Matrix
noncomputable section

variable {R : Type*} [Fintype R]

/-- Data after evaluation at one realization. D is the determinant,
A the diagonal of the adjugate along the ring, B its forward entries and
M the principal minors deleting the two endpoints of each edge. -/
def RingCertificate (D : ℝ) (A B M : R → ℝ) : Prop :=
  (∃ major : R → ℝ, (∀ i, B i ≤ major i) ∧ (∏ i, major i) ≤ ∏ i, A i) ∨
  (∃ excess : ℝ, (∏ i, B i) - (∏ i, A i) ≤ excess ∧ excess ^ 2 ≤ ∏ i, D * M i)

private theorem pure_products_lt [Nontrivial R] (u v : R → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    (∏ i, u i) + (∏ i, v i) < ∏ i, (u i + v i) := by
  classical
  obtain ⟨i,j,ne⟩ := exists_pair_ne R
  have rest : (Finset.univ.erase i).Nonempty :=
    ⟨j,Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩⟩
  have lu : (∏ t ∈ Finset.univ.erase i, u t) <
      ∏ t ∈ Finset.univ.erase i, (u t + v t) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun t _ => hu t) (fun t _ => lt_add_of_pos_right _ (hv t)) rest
  have lv : (∏ t ∈ Finset.univ.erase i, v t) <
      ∏ t ∈ Finset.univ.erase i, (u t + v t) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun t _ => hv t) (fun t _ => lt_add_of_pos_left _ (hu t)) rest
  rw [← Finset.mul_prod_erase _ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ v (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun t => u t + v t) (Finset.mem_univ i),add_mul]
  exact add_lt_add (mul_lt_mul_of_pos_left lu (hu i)) (mul_lt_mul_of_pos_left lv (hv i))

/-- The excess test controls the excess of crossing over diagonal products.
At least two edges guarantee a strictly positive mixed term even when the
polynomial comparison is only weak. -/
theorem ring_strict [Nontrivial R] (σ : Equiv.Perm R) (a b c : R → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hδ : ∀ i, 0 < a i * a (σ i) - b i * c i)
    {D : ℝ} {A B M : R → ℝ} (hD : 0 < D)
    (diag : ∀ i, A i = D * a i) (cross : ∀ i, B i = D * b i)
    (jacobi : ∀ i, D * M i = D ^ 2 * (a i * a (σ i) - b i * c i))
    (cert : RingCertificate D A B M) :
    (∏ i, (b i)^2) <
      ∏ i, (Real.sqrt (a i * a (σ i)) + Real.sqrt (a i * a (σ i) - b i * c i))^2 := by
  let u i := Real.sqrt (a i * a (σ i))
  let v i := Real.sqrt (a i * a (σ i) - b i * c i)
  have hu (i) : 0 < u i := Real.sqrt_pos.mpr (mul_pos (ha i) (ha _))
  have hv (i) : 0 < v i := Real.sqrt_pos.mpr (hδ i)
  have equ : (∏ i, u i) = ∏ i, a i := by
    have e : (∏ i, u i)^2 = (∏ i, a i)^2 := by
      rw [← Finset.prod_pow]
      have hh (i) : (u i)^2 = a i * a (σ i) := Real.sq_sqrt (mul_pos (ha i) (ha _)).le
      simp_rw [hh,Finset.prod_mul_distrib,Equiv.prod_comp σ,sq]
    exact (sq_eq_sq₀ (Finset.prod_nonneg fun i _ => (hu i).le)
      (Finset.prod_nonneg fun i _ => (ha i).le)).mp e
  let P := ∏ _ : R, D
  have hP : 0 < P := Finset.prod_pos fun _ _ => hD
  have eqA : (∏ i, A i) = P * ∏ i, u i := by rw [equ]; simp_rw [diag,Finset.prod_mul_distrib]; rfl
  have eqB : (∏ i, B i) = P * ∏ i, b i := by simp_rw [cross,Finset.prod_mul_distrib]; rfl
  have bound : (∏ i, b i) ≤ (∏ i, u i) + ∏ i, v i := by
    apply (mul_le_mul_iff_right₀ hP).mp
    rw [mul_add,← eqA,← eqB]
    rcases cert with ⟨major,le,good⟩ | ⟨excess,le,good⟩
    · have pos (i) : 0 < B i := (cross i).symm ▸ mul_pos hD (hb i)
      exact (Finset.prod_le_prod₀ (fun i _ => (pos i).le) (fun i _ => le i)).trans
        (good.trans (le_add_of_nonneg_right (mul_nonneg hP.le (Finset.prod_nonneg fun i _ => (hv i).le))))
    · have eqv : (∏ i, D * M i) = (P * ∏ i, v i)^2 := by
        have hh (i) : D * M i = (D * v i)^2 := by
          rw [jacobi,mul_pow,show (v i)^2 = _ from Real.sq_sqrt (hδ i).le]
        simp_rw [hh,Finset.prod_pow,Finset.prod_mul_distrib]
        rfl
      rw [eqv] at good
      have pos : 0 < P * ∏ i, v i := mul_pos hP (Finset.prod_pos fun i _ => hv i)
      have upper : excess ≤ P * ∏ i, v i := by nlinarith
      rw [add_comm]
      exact sub_le_iff_le_add.mp (le.trans upper)
  have strict := bound.trans_lt (pure_products_lt u v hu hv)
  rw [Finset.prod_pow,Finset.prod_pow]
  exact pow_lt_pow_left₀ strict (Finset.prod_nonneg (fun i _ => (hb i).le)) (by decide)
section Complement
variable {I : Type*} [Fintype I] [DecidableEq I]

private def keepRows (A : Matrix I I ℝ) (p : I → Prop) [DecidablePred p] : Matrix I I ℝ :=
  Matrix.of fun i j => if p i then A i j else (1 : Matrix I I ℝ) i j

private theorem det_keepRows (A : Matrix I I ℝ) (p : I → Prop) [DecidablePred p] :
    (keepRows A p).det = (A.toSquareBlockProp p).det := by
  have h (i) (hi : ¬ p i) (j) (hj : p j) : keepRows A p i j = 0 := by
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp [keepRows,hi,Matrix.one_apply,ne]
  have inside : (keepRows A p).toSquareBlockProp p = A.toSquareBlockProp p := by
    ext i j
    simp [Matrix.toSquareBlockProp_def,keepRows,i.property]
  have outside : (keepRows A p).toSquareBlockProp (fun i => ¬ p i) = 1 := by
    ext i j
    simp [Matrix.toSquareBlockProp_def,keepRows,i.property,Matrix.one_apply,Subtype.ext_iff]
  rw [Matrix.twoBlockTriangular_det _ p h,inside,outside,Matrix.det_one,mul_one]

/-- Jacobi's identity for a principal inverse block. Multiplication by
`A` replaces the retained rows of the inverse by identity rows. -/
theorem principal_inverse_det (A : Matrix I I ℝ) (unit : IsUnit A.det)
    (p : I → Prop) [DecidablePred p] :
    ((A⁻¹).toSquareBlockProp p).det * A.det =
      (A.toSquareBlockProp (fun i => ¬ p i)).det := by
  have ident : keepRows A⁻¹ p * A = keepRows A (fun i => ¬ p i) := by
    ext i j
    by_cases h : p i
    · simpa only [Matrix.mul_apply,keepRows,Matrix.of_apply,h,ite_true,not_true,ite_false]
        using congrArg (fun B : Matrix I I ℝ => B i j) (Matrix.nonsing_inv_mul A unit)
    · simpa only [Matrix.mul_apply,keepRows,Matrix.of_apply,h,ite_false,not_false_eq_true,ite_true]
        using congrArg (fun B : Matrix I I ℝ => B i j) (Matrix.one_mul A)
  rw [← det_keepRows,← det_keepRows,← Matrix.det_mul,ident]

/-- Determinant of the submatrix on the complement of the pair. -/
def deletePair (A : Matrix I I ℝ) (i j : I) : ℝ :=
  (A.toSquareBlockProp (fun k => ¬ (k = i ∨ k = j))).det

theorem inverse_pair_det (A : Matrix I I ℝ) (unit : IsUnit A.det)
    {i j : I} (ne : i ≠ j) :
    (A⁻¹ i i * A⁻¹ j j - A⁻¹ i j * A⁻¹ j i) * A.det = deletePair A i j := by
  let p := fun k => k = i ∨ k = j
  let f : Fin 2 → {k // p k} := ![⟨i,Or.inl rfl⟩,⟨j,Or.inr rfl⟩]
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      have same := congrArg Subtype.val eq
      fin_cases x <;> fin_cases y <;> first | rfl | exact (ne same).elim | exact (ne same.symm).elim
    · intro k
      rcases k.property with h | h
      · exact ⟨0,Subtype.ext h.symm⟩
      · exact ⟨1,Subtype.ext h.symm⟩
  let e := Equiv.ofBijective f bij
  have proof := principal_inverse_det A unit p
  rw [← Matrix.det_submatrix_equiv_self e,Matrix.det_fin_two] at proof
  exact proof

theorem adjugate_entry (A : Matrix I I ℝ) (unit : IsUnit A.det) (i j : I) :
    A.adjugate i j = A.det * A⁻¹ i j := by
  have he : A.adjugate = A.det • A⁻¹ := by
    calc
      _ = A.adjugate * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A unit,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  rw [he]
  rfl

end Complement

/-- The matrix-level input to the grouped-ring argument. The comparison
is made entirely with minors of the interaction matrix with reversed sign. -/
def CofactorComparison {n : ℕ} (A : PrincipalGrowth.Square n)
    (row : R ↪ Fin n) (step : Equiv.Perm R) : Prop :=
  RingCertificate A.det (fun t => A.adjugate (row t) (row t))
    (fun t => A.adjugate (row t) (row (step t)))
    (fun t => deletePair A (row t) (row (step t)))

theorem CofactorComparison.estimate [Nonempty R] {n : ℕ} {A : PrincipalGrowth.Square n}
    {row : R ↪ Fin n} {step : Equiv.Perm R} (cert : CofactorComparison A row step)
    (principal : PrincipalGrowth.PrincipalPositive n A)
    (moves : ∀ t, t ≠ step t) : RingEstimate row step (fun i j => A⁻¹ i j) := by
  have pos : 0 < A.det := PrincipalRestriction.det_submatrix_pos A principal id Function.injective_id
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr pos.ne'
  have diag (i : Fin n) : 0 < A⁻¹ i i := by
    have hd : 0 < A.adjugate i i := by
      rw [PrincipalExtension.adjugate_diag_subtype]
      exact PrincipalRestriction.det_submatrix_pos A principal _ Subtype.val_injective
    rw [adjugate_entry A unit] at hd
    exact pos_of_mul_pos_right hd pos.le
  have pair (t) : 0 < A⁻¹ (row t) (row t) * A⁻¹ (row (step t)) (row (step t)) -
      A⁻¹ (row t) (row (step t)) * A⁻¹ (row (step t)) (row t) := by
    apply pos_of_mul_pos_left _ pos.le
    rw [inverse_pair_det A unit (row.injective.ne (moves t))]
    exact PrincipalRestriction.det_submatrix_pos A principal
      (fun k : {k // ¬ (k = row t ∨ k = row (step t))} => k.val) Subtype.val_injective
  refine ⟨fun _ => diag _,fun t => (pair t).le,?_⟩
  intro hb
  obtain ⟨t⟩ := ‹Nonempty R›
  let : Nontrivial R := ⟨t,step t,moves t⟩
  refine ring_strict step (fun t => A⁻¹ (row t) (row t))
    (fun t => A⁻¹ (row t) (row (step t))) (fun t => A⁻¹ (row (step t)) (row t))
    (fun _ => diag _) hb pair pos (fun _ => adjugate_entry A unit _ _)
    (fun _ => adjugate_entry A unit _ _) ?_ cert
  intro j
  rw [← inverse_pair_det A unit (row.injective.ne (moves j))]
  ring

end
end Maths.SixSpeciesClassification.CondensedReturns
