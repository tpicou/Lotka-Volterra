import Maths.SixSpeciesClassification.ProfileAFaceExtension

/-! Actual-coefficient elimination on every formal Profile A face. The
identities include unphysical faces and non-strict or zero invasion rates. -/
namespace Maths.SixSpeciesClassification.ProfileAGrowthTransport
open Matrix ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
noncomputable section

def eliminationRow (B : Interaction) (S : Face) (i : Fin 6) : S → ℝ :=
  (fun k : S => B i k) ᵥ* (faceMatrix B S)⁻¹

def reducedCoefficient (B : Interaction) (S : Face) (i j : Fin 6) : ℝ :=
  B i j + ∑ k : S, eliminationRow B S i k * B k j

/-- Multiplying the inverse row by its original resident block cancels
the original row. The minus sign comes from `faceMatrix = -B`. -/
theorem eliminationRow_resident (B : Interaction) (hB : RealizesCanonical B)
    (S : Face) (i : Fin 6) (j : S) :
    ∑ k : S, eliminationRow B S i k * B k j = -B i j := by
  have h := congrFun (Matrix.vecMul_vecMul (fun k : S => B i k)
    (faceMatrix B S)⁻¹ (faceMatrix B S)) j
  rw [Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (faceMatrix_det_pos B hB S).ne'), Matrix.vecMul_one] at h
  change (∑ k : S, eliminationRow B S i k * (-B k j)) = B i j at h
  simp only [mul_neg, Finset.sum_neg_distrib] at h
  linarith

theorem reducedCoefficient_resident (B : Interaction) (hB : RealizesCanonical B)
    (S : Face) (i j : Fin 6) (hj : j ∈ S) :
    reducedCoefficient B S i j = 0 := by
  have h := eliminationRow_resident B hB S i ⟨j,hj⟩
  dsimp only at h
  unfold reducedCoefficient
  rw [h,add_neg_cancel]

/-- The affine weighted growth identity holds at arbitrary populations;
its coefficients do not depend on the intrinsic-growth vector. -/
theorem weighted_growth_difference (B : Interaction) (r x y : State)
    (S : Face) (i : Fin 6) :
    growth B r y i - growth B r x i +
        ∑ k : S, eliminationRow B S i k * (growth B r y k - growth B r x k) =
      ∑ j, reducedCoefficient B S i j * (y j-x j) := by
  have diff (k : Fin 6) : growth B r y k - growth B r x k =
      ∑ j, B k j * (y j-x j) := by
    simp only [growth,mul_sub,Finset.sum_sub_distrib]
    ring
  simp only [diff, reducedCoefficient, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Eliminating common resident equations gives the actual difference of
invasion growth, not a comparison of unrelated sign flags. -/
theorem common_resident_difference (B : Interaction) (r x y : State)
    (S : Face) (i : Fin 6)
    (hx : ∀ k ∈ S, growth B r x k = 0)
    (hy : ∀ k ∈ S, growth B r y k = 0) :
    growth B r y i - growth B r x i =
      ∑ j, reducedCoefficient B S i j * (y j-x j) := by
  have h := weighted_growth_difference B r x y S i
  simpa only [hx _ (Subtype.property _),hy _ (Subtype.property _),
    sub_self,mul_zero,Finset.sum_const_zero,add_zero] using h

/-- A formal face is annihilated by the reduced row, since it is zero
outside the resident set and the reduced coefficients vanish inside it. -/
theorem reduced_formal_sum (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) :
    ∑ j, reducedCoefficient B S i j * formalFace B r S j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ S
  · rw [reducedCoefficient_resident B hB S i j hj,zero_mul]
  · rw [formalFace_absent B r S j hj,mul_zero]

/-- Principal-basis expansion at an arbitrary population. This is the
semantic identity used by the scanner's basis sign-propagation rule. -/
theorem formalRate_expansion (B : Interaction) (r x : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) :
    formalRate B r S i = growth B r x i +
        ∑ k : S, eliminationRow B S i k * growth B r x k -
        ∑ j, reducedCoefficient B S i j * x j := by
  have h := weighted_growth_difference B r x (formalFace B r S) S i
  simp only [formalFace_resident B r hB S _ (Subtype.property _),
    zero_sub,mul_neg,Finset.sum_neg_distrib,mul_sub,Finset.sum_sub_distrib,
    reduced_formal_sum B r hB S i,zero_sub] at h
  change formalRate B r S i - growth B r x i +
    -(∑ k : S, eliminationRow B S i k * growth B r x k) = _ at h
  linarith

/-- Pairwise formal-rate comparison after eliminating their common
residents. Physicality is not needed for this exact equality. -/
theorem formalRate_difference (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S T : Face) (i : Fin 6) :
    formalRate B r T i - formalRate B r S i =
      ∑ j, reducedCoefficient B (S ∩ T) i j *
        (formalFace B r T j-formalFace B r S j) := by
  apply common_resident_difference
  · intro k hk
    exact formalFace_resident B r hB S k (Finset.mem_inter.mp hk).1
  · intro k hk
    exact formalFace_resident B r hB T k (Finset.mem_inter.mp hk).2

/-- Physicality used by the finite scanner, expressed without a mask
encoding. Absent coordinates and resident equations are already proved. -/
def Physical (B : Interaction) (r : State) (S : Face) : Prop :=
  ∀ i ∈ S, 0 < formalFace B r S i

private theorem comparison_term_nonneg (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S T : Face) (i : Fin 6)
    (hS : Physical B r S) (hT : Physical B r T)
    (henter : ∀ j ∈ T, j ∉ S → 0 ≤ reducedCoefficient B (S ∩ T) i j)
    (hleave : ∀ j ∈ S, j ∉ T → reducedCoefficient B (S ∩ T) i j ≤ 0)
    (j : Fin 6) :
    0 ≤ reducedCoefficient B (S ∩ T) i j *
      (formalFace B r T j-formalFace B r S j) := by
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T
  · rw [reducedCoefficient_resident B hB (S ∩ T) i j (Finset.mem_inter.mpr ⟨hs,ht⟩),zero_mul]
  · rw [formalFace_absent B r T j ht,zero_sub,mul_neg]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hleave j hs ht) (hS j hs).le)
  · rw [formalFace_absent B r S j hs,sub_zero]
    exact mul_nonneg (henter j ht hs) (hT j ht).le
  · rw [formalFace_absent B r T j ht,formalFace_absent B r S j hs,sub_self,mul_zero]

/-- Soundness of the scanner's weak pairwise growth-order rule. Every
sign hypothesis refers to an explicitly defined actual Schur coefficient. -/
theorem formalRate_mono (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S T : Face) (i : Fin 6)
    (hS : Physical B r S) (hT : Physical B r T)
    (henter : ∀ j ∈ T, j ∉ S → 0 ≤ reducedCoefficient B (S ∩ T) i j)
    (hleave : ∀ j ∈ S, j ∉ T → reducedCoefficient B (S ∩ T) i j ≤ 0) :
    formalRate B r S i ≤ formalRate B r T i := by
  apply sub_nonneg.mp
  rw [formalRate_difference B r hB S T i]
  exact Finset.sum_nonneg (fun j _ =>
    comparison_term_nonneg B r hB S T i hS hT henter hleave j)

/-- Strict pairwise order needs a strictly signed coefficient of a species
whose positive resident population occurs in exactly one endpoint. -/
theorem formalRate_strictMono (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S T : Face) (i : Fin 6)
    (hS : Physical B r S) (hT : Physical B r T)
    (henter : ∀ j ∈ T, j ∉ S → 0 ≤ reducedCoefficient B (S ∩ T) i j)
    (hleave : ∀ j ∈ S, j ∉ T → reducedCoefficient B (S ∩ T) i j ≤ 0)
    (hstrict : (∃ j ∈ T, j ∉ S ∧ 0 < reducedCoefficient B (S ∩ T) i j) ∨
      (∃ j ∈ S, j ∉ T ∧ reducedCoefficient B (S ∩ T) i j < 0)) :
    formalRate B r S i < formalRate B r T i := by
  apply sub_pos.mp
  rw [formalRate_difference B r hB S T i]
  apply Finset.sum_pos' (fun j _ =>
    comparison_term_nonneg B r hB S T i hS hT henter hleave j)
  rcases hstrict with ⟨j,ht,hs,hj⟩ | ⟨j,hs,ht,hj⟩
  · refine ⟨j,Finset.mem_univ _,?_⟩
    rw [formalFace_absent B r S j hs,sub_zero]
    exact mul_pos hj (hT j ht)
  · refine ⟨j,Finset.mem_univ _,?_⟩
    rw [formalFace_absent B r T j ht,zero_sub,mul_neg]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hj (hS j hs))

def rateCoefficient (B : Interaction) (S : Face) (i j : Fin 6) : ℝ :=
  (if i = j then 1 else 0) +
    ∑ k : S, if (k : Fin 6) = j then eliminationRow B S i k else 0

theorem formalRate_basis_expansion (B : Interaction) (r x : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) :
    formalRate B r S i = ∑ j, (rateCoefficient B S i j * growth B r x j -
      reducedCoefficient B S i j * x j) := by
  rw [formalRate_expansion B r x hB S i,Finset.sum_sub_distrib]
  congr 1
  simp only [rateCoefficient,add_mul,Finset.sum_add_distrib,Finset.sum_mul,
    ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- A principal-basis sign deduction is sound if all its actual terms are
nonnegative and one is strictly positive. The generator must still prove
the coefficient and input-sign conditions yielding these inequalities. -/
theorem formalRate_positive_of_basis (B : Interaction) (r x : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6)
    (hweak : ∀ j, 0 ≤ rateCoefficient B S i j * growth B r x j -
      reducedCoefficient B S i j * x j)
    (hstrict : ∃ j, 0 < rateCoefficient B S i j * growth B r x j -
      reducedCoefficient B S i j * x j) : 0 < formalRate B r S i := by
  rw [formalRate_basis_expansion B r x hB S i]
  obtain ⟨j,hj⟩ := hstrict
  exact Finset.sum_pos' (fun k _ => hweak k) ⟨j,Finset.mem_univ _,hj⟩

theorem formalRate_nonpositive_of_basis (B : Interaction) (r x : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6)
    (hweak : ∀ j, rateCoefficient B S i j * growth B r x j -
      reducedCoefficient B S i j * x j ≤ 0) : formalRate B r S i ≤ 0 := by
  rw [formalRate_basis_expansion B r x hB S i]
  exact Finset.sum_nonpos (fun j _ => hweak j)

end
end Maths.SixSpeciesClassification.ProfileAGrowthTransport
