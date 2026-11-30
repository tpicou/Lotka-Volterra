import Maths.SixSpeciesClassification.ProfileAFormalFaces
import Maths.SixSpeciesClassification.FiniteGrowthSeparation

/-! Positive left weights for the corrected outsider matrix.

Resident elimination is performed by the already constructed formal face
solver. The full P-matrix sign theorem then excludes a nonnegative
outsider vector with nonnegative corrected growth. This is the algebraic
ingredient of zero-rate resident-set isolation, not an isolation or
permanence theorem by itself. -/

namespace Maths.SixSpeciesClassification.OutsiderWeights
open Matrix ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
noncomputable section

/-- Unit outsider input together with its resident correction. -/
def correctedColumn (B : Interaction) (I : Face) (k : Fin 6) : State :=
  Pi.single k 1 + formalFace B (fun i => B i k) I

/-- Elimination cancels each resident row exactly. -/
theorem correctedColumn_resident_of_principal (B : Interaction) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) (k i : Fin 6) (hi : i ∈ I) :
    ∑ j, B i j * correctedColumn B I k j = 0 := by
  have hr := formalFace_resident_of_principal B (fun i => B i k) hB I i hi
  simpa [growth, correctedColumn, mul_add, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite, eq_comm] using hr

theorem correctedColumn_resident (B : Interaction) (hB : RealizesCanonical B)
    (I : Face) (k i : Fin 6) (hi : i ∈ I) :
    ∑ j, B i j * correctedColumn B I k j = 0 :=
  correctedColumn_resident_of_principal B (ProfileAPrincipalMinors.original_principal_positive B hB) I k i
    hi

private theorem correctedColumn_outside (B : Interaction) (I : Face)
    (k i : Fin 6) (hi : i ∉ I) :
    correctedColumn B I k i = (Pi.single k (1:ℝ) : State) i := by
  simp [correctedColumn, formalFace_absent B _ I i hi]

/-- Any selected outsider set admits strictly positive left weights whose
product with every corrected outsider column is strictly negative.
No feasibility or nonzero external-rate assumption is required. -/
theorem exists_negative_outsider_weights_of_principal (B : Interaction) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I U : Face) (hIU : Disjoint I U) :
    ∃ p : U → ℝ, (∀ i, 0 < p i) ∧
      ∀ k : U, (∑ i : U, p i * (∑ j, B i j * correctedColumn B I k j)) < 0 := by
  classical
  let G : U → U → ℝ := fun k i => -(∑ j, B i j * correctedColumn B I k j)
  have escape : ∀ w : U → ℝ, (∀ k, 0 ≤ w k) → 0 < ∑ k, w k →
      ∃ i, 0 < ∑ k, w k * G k i := by
    intro w hw hsum
    let z : State := fun j => ∑ k : U, w k * correctedColumn B I k j
    have outside (i : Fin 6) (hi : i ∉ I) :
        z i = if h : i ∈ U then w ⟨i,h⟩ else 0 := by
      dsimp [z]
      simp only [correctedColumn_outside B I _ i hi]
      by_cases hU : i ∈ U
      · rw [dite_eq_left hU]
        rw [Finset.sum_eq_single (⟨i,hU⟩ : U)]
        · simp
        · intro b _ hb
          have hne : (b : Fin 6) ≠ i := by
            intro h
            apply hb
            exact Subtype.ext h
          simp [Ne.symm hne]
        · simp
      · rw [dite_eq_right hU]
        apply Finset.sum_eq_zero
        intro b _
        have hne : (b : Fin 6) ≠ i := fun h => hU (h ▸ b.property)
        simp [Ne.symm hne]
    have notin (k : U) : (k : Fin 6) ∉ I :=
      fun h => Finset.disjoint_left.mp hIU h k.property
    have atU (k : U) : z k = w k := by
      simpa using outside k (notin k)
    have resident (i : Fin 6) (hi : i ∈ I) : ∑ j, B i j * z j = 0 := by
      simp only [z, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, mul_comm (B i _) (w _), mul_assoc, ← Finset.mul_sum]
      simp [correctedColumn_resident_of_principal B hB I _ i hi]
    have nz : z ≠ 0 := by
      intro hz
      have allzero : ∀ k : U, w k = 0 := by
        intro k
        rw [← atU k, hz]
        rfl
      simp [allzero] at hsum
    obtain ⟨i,hi⟩ := PrincipalGrowth.sign_of_nonzero (-B)
      hB z nz
    change 0 < z i * (∑ j, -(B i j) * z j) at hi
    simp only [neg_mul, Finset.sum_neg_distrib] at hi
    have hiI : i ∉ I := by
      intro h
      rw [resident i h, neg_zero, mul_zero] at hi
      exact lt_irrefl _ hi
    have hiU : i ∈ U := by
      by_contra hn
      rw [outside i hiI, dite_eq_right hn, zero_mul] at hi
      exact lt_irrefl _ hi
    have ratepos : 0 < -(∑ j, B i j * z j) := by
      rw [atU ⟨i,hiU⟩] at hi
      exact (mul_pos_iff.mp hi).resolve_right (fun h => (hw ⟨i,hiU⟩).not_gt h.1) |>.2
    refine ⟨⟨i,hiU⟩, ?_⟩
    have equality : (∑ k, w k * G k ⟨i,hiU⟩) = -(∑ j, B i j * z j) := by
      simp only [G, mul_neg, Finset.sum_neg_distrib]
      congr 1
      simp only [z, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rwa [equality]
  obtain ⟨p,hp,positive⟩ := FiniteGrowthSeparation.positive_weights_of_mixtures G escape
  refine ⟨p,hp,fun k => ?_⟩
  have h := positive k
  simp only [G, mul_neg, Finset.sum_neg_distrib] at h
  exact neg_pos.mp h

theorem exists_negative_outsider_weights (B : Interaction) (hB : RealizesCanonical B)
    (I U : Face) (hIU : Disjoint I U) :
    ∃ p : U → ℝ, (∀ i, 0 < p i) ∧
      ∀ k : U, (∑ i : U, p i * (∑ j, B i j * correctedColumn B I k j)) < 0 :=
  exists_negative_outsider_weights_of_principal B
    (ProfileAPrincipalMinors.original_principal_positive B hB) I U hIU

end
end Maths.SixSpeciesClassification.OutsiderWeights
