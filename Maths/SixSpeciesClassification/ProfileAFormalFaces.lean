import Maths.SixSpeciesClassification.PrincipalRestriction
import Maths.SixSpeciesClassification.ProfileAPrincipalMinors

/-! Unique formal face solutions for every original profile A realization.
Formal resident coordinates may be negative or zero. No positive equilibrium,
physicality, or missing-species sign assumption is required. -/
namespace Maths.SixSpeciesClassification.ProfileAFormalFaces
open Matrix ProfileARealization PositiveEquilibriumNormalization
noncomputable section

abbrev Face := Finset (Fin 6)

def faceMatrix (B : Interaction) (S : Face) : Matrix S S ℝ :=
  Matrix.submatrix (-B) (fun i : S => (i : Fin 6)) (fun i : S => (i : Fin 6))

def residentVector (B : Interaction) (r : State) (S : Face) : S → ℝ :=
  (faceMatrix B S)⁻¹ *ᵥ (fun i : S => r i)

def formalFace (B : Interaction) (r : State) (S : Face) : State :=
  fun i => if hi : i ∈ S then residentVector B r S ⟨i, hi⟩ else 0

def formalRate (B : Interaction) (r : State) (S : Face) (i : Fin 6) : ℝ :=
  growth B r (formalFace B r S) i

/-- Every original principal face matrix is nonsingular, including the
empty matrix, whose determinant is one. -/
theorem faceMatrix_det_pos (B : Interaction) (hB : RealizesCanonical B) (S : Face) :
    0 < (faceMatrix B S).det :=
  PrincipalRestriction.det_finset_pos (-B)
    (ProfileAPrincipalMinors.original_principal_positive B hB) S

theorem faceMatrix_det_pos_of_principal (B : Interaction)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) : 0 < (faceMatrix B S).det :=
  PrincipalRestriction.det_finset_pos (-B) hB S

theorem residentVector_equation_of_principal (B : Interaction) (r : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) :
    faceMatrix B S *ᵥ residentVector B r S = fun i : S => r i := by
  rw [residentVector, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (faceMatrix_det_pos_of_principal B hB S).ne'),
    Matrix.one_mulVec]

theorem residentVector_equation (B : Interaction) (r : State) (hB : RealizesCanonical B) :
    ∀ S : Face, faceMatrix B S *ᵥ residentVector B r S = fun i : S => r i :=
  residentVector_equation_of_principal B r (ProfileAPrincipalMinors.original_principal_positive B hB)

@[simp] theorem formalFace_absent (B : Interaction) (r : State) (S : Face)
    (i : Fin 6) (hi : i ∉ S) : formalFace B r S i = 0 := by
  simp [formalFace, hi]

@[simp] theorem formalFace_present (B : Interaction) (r : State) (S : Face)
    (i : S) : formalFace B r S i = residentVector B r S i := by
  simp [formalFace, i.property]

/-- Restriction of a vector supported on S preserves the actual resident
matrix equations, with the sign from `faceMatrix = -B`. -/
theorem faceMatrix_mulVec (B : Interaction) (S : Face) (x : State)
    (hx : ∀ i, i ∉ S → x i = 0) (i : S) :
    (faceMatrix B S *ᵥ (fun j : S => x j)) i = -∑ j, B i j * x j := by
  change (∑ j : S, -(B i j) * x j) = -∑ j, B i j * x j
  simp only [neg_mul, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_coe_sort S (fun j => B i j * x j)]
  apply Finset.sum_subset (Finset.subset_univ S)
  intro j _ hj
  simp [hx j hj]

/-- Every resident equation of the original system vanishes at its formal
face. Its resident populations need not be positive. -/
theorem formalFace_resident_of_principal (B : Interaction) (r : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    growth B r (formalFace B r S) i = 0 := by
  have heq := congrFun (residentVector_equation_of_principal B r hB S) ⟨i, hi⟩
  have hrestrict : (fun j : S => formalFace B r S j) = residentVector B r S := by
    funext j
    exact formalFace_present B r S j
  rw [← hrestrict, faceMatrix_mulVec B S (formalFace B r S)
    (formalFace_absent B r S)] at heq
  dsimp only at heq
  dsimp [growth]
  linarith

theorem formalFace_resident (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    growth B r (formalFace B r S) i = 0 :=
  formalFace_resident_of_principal B r (ProfileAPrincipalMinors.original_principal_positive B hB) S i hi

theorem formalRate_resident_of_principal (B : Interaction) (r : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    formalRate B r S i = 0 := formalFace_resident_of_principal B r hB S i hi

@[simp] theorem formalRate_resident (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (i : Fin 6) (hi : i ∈ S) :
    formalRate B r S i = 0 :=
  formalFace_resident B r hB S i hi

/-- Absent coordinates and resident equations characterize the formal face
uniquely, without nonnegativity, saturation, or complementarity. -/
theorem formalFace_unique_of_det_ne_zero (B : Interaction) (r : State)
    (S : Face) (hS : (faceMatrix B S).det ≠ 0) (x : State)
    (hx : ∀ i, i ∉ S → x i = 0)
    (hr : ∀ i, i ∈ S → growth B r x i = 0) : x = formalFace B r S := by
  have heq : faceMatrix B S *ᵥ (fun i : S => x i) = fun i : S => r i := by
    funext i
    rw [faceMatrix_mulVec B S x hx i]
    have h := hr i i.property
    dsimp [growth] at h
    linarith
  have hcoords : (fun j : S => x j) = residentVector B r S := by
    rw [residentVector, ← heq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS), Matrix.one_mulVec]
  funext i
  by_cases hi : i ∈ S
  · have h := congrFun hcoords ⟨i, hi⟩
    simpa [formalFace, hi] using h
  · simp [hx i hi, formalFace, hi]

theorem formalFace_unique_of_principal (B : Interaction) (r : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) (x : State)
    (hx : ∀ i, i ∉ S → x i = 0) (hr : ∀ i, i ∈ S → growth B r x i = 0) :
    x = formalFace B r S :=
  formalFace_unique_of_det_ne_zero B r S (faceMatrix_det_pos_of_principal B hB S).ne' x hx hr

theorem formalFace_unique (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) (x : State)
    (hx : ∀ i, i ∉ S → x i = 0)
    (hr : ∀ i, i ∈ S → growth B r x i = 0) : x = formalFace B r S :=
  formalFace_unique_of_det_ne_zero B r S (faceMatrix_det_pos B hB S).ne' x hx hr

theorem formalFace_existsUnique (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S : Face) :
    ∃! x : State, (∀ i, i ∉ S → x i = 0) ∧
      (∀ i, i ∈ S → growth B r x i = 0) := by
  refine ⟨formalFace B r S, ⟨formalFace_absent B r S,
    formalFace_resident B r hB S⟩, ?_⟩
  intro x hx
  exact formalFace_unique B r hB S x hx.1 hx.2

@[simp] theorem formalFace_empty (B : Interaction) (r : State) :
    formalFace B r ∅ = 0 := by
  funext i
  simp [formalFace]

@[simp] theorem formalRate_empty (B : Interaction) (r : State) (i : Fin 6) :
    formalRate B r ∅ i = r i := by
  simp [formalRate, growth]

/-- A supplied physical face agrees with its formal solution. The mask is
interpreted in the original canonical species coordinates. -/
theorem physical_eq_formal (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (mask : ℕ) (x : State)
    (hx : FacePhysical B r mask x) :
    x = formalFace B r (Finset.univ.filter (ProfileACanonical.present mask)) := by
  apply formalFace_unique B r hB
  · intro i hi
    exact hx.absent i (by simpa using hi)
  · intro i hi
    exact hx.resident i (by simpa using hi)

end
end Maths.SixSpeciesClassification.ProfileAFormalFaces
