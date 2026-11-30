import Maths.SixSpeciesClassification.OutsiderWeights

/-! Exact original-matrix growth correction for resident logarithms.
These identities are algebraic; no positive trajectory, tube, or isolation
conclusion is assumed or constructed here. -/

namespace Maths.SixSpeciesClassification.CorrectedGrowth
open Matrix ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
noncomputable section

/-- The coefficients added to resident logarithms to eliminate resident
population deviations from outsider i's growth. -/
def residentCoefficient (B : Interaction) (I : Face) (i : Fin 6) (j : I) : ℝ :=
  ∑ k : I, B i k * (faceMatrix B I)⁻¹ k j

def correctedCoefficient (B : Interaction) (I : Face) (i k : Fin 6) : ℝ :=
  B i k + ∑ j : I, residentCoefficient B I i j * B j k

def correctedRate (B : Interaction) (r : State) (I : Face)
    (i : Fin 6) (x : State) : ℝ :=
  growth B r x i + ∑ j : I, residentCoefficient B I i j * growth B r x j

/-- Resident columns cancel exactly. The inverse is of -B_II. -/
theorem resident_cancellation_of_principal (B : Interaction) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) (i : Fin 6) (l : I) :
    (∑ j : I, residentCoefficient B I i j * B j l) = -B i l := by
  have hinv : (faceMatrix B I)⁻¹ * faceMatrix B I = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (faceMatrix_det_pos_of_principal B hB I).ne')
  have hrow : (∑ j : I, residentCoefficient B I i j * faceMatrix B I j l) = B i l := by
    calc
      _ = ∑ k : I, B i k * (∑ j : I, (faceMatrix B I)⁻¹ k j * faceMatrix B I j l) := by
        simp only [residentCoefficient, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ k : I, B i k * (1 : Matrix I I ℝ) k l := by
        simp_rw [← Matrix.mul_apply, hinv]
      _ = B i l := by simp [Matrix.one_apply, mul_ite]
  change (∑ j : I, residentCoefficient B I i j * -(B j l)) = B i l at hrow
  simp only [mul_neg, Finset.sum_neg_distrib] at hrow
  linarith

theorem resident_cancellation (B : Interaction) (hB : RealizesCanonical B)
    (I : Face) (i : Fin 6) (l : I) :
    (∑ j : I, residentCoefficient B I i j * B j l) = -B i l :=
  resident_cancellation_of_principal B (ProfileAPrincipalMinors.original_principal_positive B hB) I i l

theorem correctedCoefficient_resident_of_principal (B : Interaction) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) (i : Fin 6) (k : Fin 6) (hk : k ∈ I) :
    correctedCoefficient B I i k = 0 := by
  have h := resident_cancellation_of_principal B hB I i ⟨k,hk⟩
  simp only [correctedCoefficient, h, add_neg_cancel]

theorem correctedCoefficient_resident (B : Interaction) (hB : RealizesCanonical B)
    (I : Face) (i : Fin 6) (k : Fin 6) (hk : k ∈ I) :
    correctedCoefficient B I i k = 0 :=
  correctedCoefficient_resident_of_principal B (ProfileAPrincipalMinors.original_principal_positive B hB)
    I i k hk

/-- The constant corrected rate is precisely the original formal invasion
rate. This definition identity does not require feasibility. -/
theorem constant_rate (B : Interaction) (r : State) (I : Face) (i : Fin 6) :
    r i + (∑ j : I, residentCoefficient B I i j * r j) = formalRate B r I i := by
  have restrict : (∑ k, B i k * formalFace B r I k) =
      ∑ k : I, B i k * residentVector B r I k := by
    calc
      _ = ∑ k ∈ I, B i k * formalFace B r I k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ I)
        intro k _ hk
        simp [formalFace_absent B r I k hk]
      _ = ∑ k : I, B i k * formalFace B r I k := (Finset.sum_coe_sort I _).symm
      _ = _ := by simp only [formalFace_present]
  unfold formalRate growth
  rw [restrict]
  congr 1
  change (∑ j : I, (∑ k : I, B i k * (faceMatrix B I)⁻¹ k j) * r j) =
    ∑ k : I, B i k * (∑ j : I, (faceMatrix B I)⁻¹ k j * r j)
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Schur-corrected coefficient agrees with the already constructed
corrected outsider column, including its exact sign. -/
theorem coefficient_eq_column (B : Interaction) (I : Face) (i k : Fin 6) :
    correctedCoefficient B I i k =
      ∑ l, B i l * OutsiderWeights.correctedColumn B I k l := by
  have h := constant_rate B (fun j => B j k) I i
  simpa [correctedCoefficient, formalRate, growth, OutsiderWeights.correctedColumn,
    mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, eq_comm] using h

private theorem correctedRate_expand (B : Interaction) (r : State)
    (I : Face) (i : Fin 6) (x : State) :
    correctedRate B r I i x = formalRate B r I i +
      ∑ k, correctedCoefficient B I i k * x k := by
  have cross : (∑ j : I, residentCoefficient B I i j * (∑ k, B j k * x k)) =
      ∑ k, (∑ j : I, residentCoefficient B I i j * B j k) * x k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← constant_rate B r I i]
  simp only [correctedRate, growth, mul_add, Finset.sum_add_distrib,
    correctedCoefficient, add_mul, Finset.sum_add_distrib]
  rw [cross]
  ring

/-- Exact corrected growth depends only on its formal rate and outsider
populations. Resident populations and their deviations cancel. -/
theorem corrected_rate_of_principal (B : Interaction) (r : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) (i : Fin 6) (x : State) :
    correctedRate B r I i x = formalRate B r I i +
      ∑ k ∈ Finset.univ \ I,
        (∑ l, B i l * OutsiderWeights.correctedColumn B I k l) * x k := by
  rw [correctedRate_expand]
  congr 1
  calc
    _ = ∑ k ∈ Finset.univ \ I, correctedCoefficient B I i k * x k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hkI : k ∈ I := by simpa using hk
      rw [correctedCoefficient_resident_of_principal B hB I i k hkI, zero_mul]
    _ = _ := by simp_rw [coefficient_eq_column]

theorem corrected_rate (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (I : Face) (i : Fin 6) (x : State) :
    correctedRate B r I i x = formalRate B r I i +
      ∑ k ∈ Finset.univ \ I,
        (∑ l, B i l * OutsiderWeights.correctedColumn B I k l) * x k :=
  corrected_rate_of_principal B r (ProfileAPrincipalMinors.original_principal_positive B hB) I i x

end
end Maths.SixSpeciesClassification.CorrectedGrowth
