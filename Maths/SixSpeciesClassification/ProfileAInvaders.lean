import Maths.SixSpeciesClassification.ProfileAPrincipalMinors

/-! The original interaction matrix's P-matrix property forces a strictly
positive missing-species growth rate at every proper physical equilibrium.
This is an algebraic invader statement, not a resident-attractor theorem. -/

namespace Maths.SixSpeciesClassification.ProfileAInvaders
open Matrix ProfileARealization PositiveEquilibriumNormalization
noncomputable section

/-- If the negative interaction matrix is a P-matrix and a full positive
equilibrium exists, every equilibrium with a missing coordinate has a
strictly positive growth rate in some missing coordinate. -/
theorem missing_invader_of_principal_positive {n : ℕ}
    (B : Fin n → Fin n → ℝ) (hB : PrincipalGrowth.PrincipalPositive n (-B))
    (r q x : Fin n → ℝ) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (stationary : ∀ i, x i * growth B r x i = 0)
    (missing : ∃ i, x i = 0) :
    ∃ i, x i = 0 ∧ 0 < growth B r x i := by
  have hdiff : q-x ≠ 0 := by
    obtain ⟨i,hi⟩ := missing
    intro h
    have hz := congrFun h i
    change q i-x i = 0 at hz
    rw [hi, sub_zero] at hz
    exact (hq i).ne' hz
  obtain ⟨i,hi⟩ := PrincipalGrowth.sign_of_nonzero (-B) hB (q-x) hdiff
  have rate : ((-B) *ᵥ (q-x)) i = growth B r x i := by
    have hzero := heq i
    change r i + ∑ j, B i j * q j = 0 at hzero
    change (∑ j, -(B i j) * (q j-x j)) = r i + ∑ j, B i j * x j
    simp only [mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    linarith
  rw [rate] at hi
  change 0 < (q i-x i) * growth B r x i at hi
  have hx : x i = 0 := by
    by_contra hn
    have hg := (mul_eq_zero.mp (stationary i)).resolve_left hn
    rw [hg,mul_zero] at hi
    exact lt_irrefl _ hi
  refine ⟨i,hx,?_⟩
  rw [hx, sub_zero] at hi
  exact (mul_pos_iff_of_pos_left (hq i)).mp hi

/-- The generic invader property for the original coefficients of every
profile A realization, with no invasion-sign assumptions. -/
theorem original_missing_invader (B : Interaction) (r q x : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, Maths.Counterexample.perCapita B r q i = 0)
    (stationary : ∀ i, x i * Maths.Counterexample.perCapita B r x i = 0)
    (missing : ∃ i, x i = 0) :
    ∃ i, x i = 0 ∧ 0 < Maths.Counterexample.perCapita B r x i :=
  missing_invader_of_principal_positive B
    (ProfileAPrincipalMinors.original_principal_positive B hB) r q x hq heq stationary missing

/-- A literal proper face's resident equations and positivity suffice to
locate an absent species with strictly positive original growth. -/
theorem physical_face_invader (B : Interaction) (r q x : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (mask : ℕ)
    (physical : FacePhysical B r mask x)
    (proper : ∃ i : Fin 6, ¬ ProfileACanonical.present mask i) :
    ∃ i, ¬ ProfileACanonical.present mask i ∧ 0 < growth B r x i := by
  have stationary (i : Fin 6) : x i * growth B r x i = 0 := by
    by_cases hi : ProfileACanonical.present mask i
    · rw [physical.resident i hi, mul_zero]
    · rw [physical.absent i hi, zero_mul]
  obtain ⟨j,hj⟩ := proper
  obtain ⟨i,hx,hg⟩ := original_missing_invader B r q x hB hq heq stationary
    ⟨j,physical.absent j hj⟩
  exact ⟨i,fun hi => (physical.positive i hi).ne' hx,hg⟩

end
end Maths.SixSpeciesClassification.ProfileAInvaders
