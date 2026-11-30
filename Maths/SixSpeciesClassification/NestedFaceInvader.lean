import Maths.SixSpeciesClassification.ProfileAFormalFaces

/-! A pure-loss transition between distinct physical resident faces is
impossible. This supplies the nonempty gain-set guard in the finite
proper-face weak-invasion-graph certificate. No dynamical decomposition
or persistence conclusion is assumed or asserted. -/
namespace Maths.SixSpeciesClassification.NestedFaceInvader
open Matrix ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
noncomputable section

theorem nested_face_invader {n : ℕ}
    (B : Fin n → Fin n → ℝ) (hB : PrincipalGrowth.PrincipalPositive n (-B))
    (r q x : Fin n → ℝ) (S T : Finset (Fin n))
    (hTS : T ⊆ S) (hne : S ≠ T)
    (hqzero : ∀ i, i ∉ S → q i = 0)
    (hqpos : ∀ i ∈ S, 0 < q i)
    (hqeq : ∀ i ∈ S, growth B r q i = 0)
    (hxzero : ∀ i, i ∉ T → x i = 0)
    (hxeq : ∀ i ∈ T, growth B r x i = 0) :
    ∃ i, i ∈ S ∧ i ∉ T ∧ 0 < growth B r x i := by
  classical
  have hST : ¬ S ⊆ T := fun h => hne (Finset.Subset.antisymm h hTS)
  obtain ⟨j,hjS,hjT⟩ := Finset.not_subset.mp hST
  have hdiff : q-x ≠ 0 := by
    intro h
    have hz := congrFun h j
    change q j-x j = 0 at hz
    rw [hxzero j hjT, sub_zero] at hz
    exact (hqpos j hjS).ne' hz
  have rate (i : Fin n) : ((-B) *ᵥ (q-x)) i =
      growth B r x i - growth B r q i := by
    change (∑ j, -(B i j) * (q j-x j)) =
      (r i + ∑ j, B i j*x j) - (r i + ∑ j, B i j*q j)
    simp only [mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  obtain ⟨i,hi⟩ := PrincipalGrowth.sign_of_nonzero (-B) hB (q-x) hdiff
  rw [rate] at hi
  change 0 < (q i-x i) * (growth B r x i-growth B r q i) at hi
  have hiS : i ∈ S := by
    by_contra hn
    have hiT : i ∉ T := fun h => hn (hTS h)
    rw [hqzero i hn,hxzero i hiT,sub_self,zero_mul] at hi
    exact lt_irrefl _ hi
  have hiT : i ∉ T := by
    intro h
    rw [hxeq i h,hqeq i hiS,sub_self,mul_zero] at hi
    exact lt_irrefl _ hi
  refine ⟨i,hiS,hiT,?_⟩
  rw [hxzero i hiT,sub_zero,hqeq i hiS,sub_zero] at hi
  exact (mul_pos_iff_of_pos_left (hqpos i hiS)).mp hi

theorem formal_nested_invader (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S T : Face) (hTS : T ⊆ S) (hne : S ≠ T)
    (physicalS : ∀ i ∈ S, 0 < formalFace B r S i) :
    ∃ i, i ∈ S ∧ i ∉ T ∧ 0 < formalRate B r T i :=
  nested_face_invader B (ProfileAPrincipalMinors.original_principal_positive B hB)
    r (formalFace B r S) (formalFace B r T) S T hTS hne
    (formalFace_absent B r S) physicalS (formalFace_resident B r hB S)
    (formalFace_absent B r T) (formalFace_resident B r hB T)

theorem nonempty_gain_of_nonpositive_losses (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (S T : Face) (hne : S ≠ T)
    (physicalS : ∀ i ∈ S, 0 < formalFace B r S i)
    (losses : ∀ i ∈ S, i ∉ T → formalRate B r T i ≤ 0) :
    ∃ i, i ∈ T ∧ i ∉ S := by
  classical
  by_contra! hn
  have hTS : T ⊆ S := by
    intro i hi
    exact hn i hi
  obtain ⟨i,hiS,hiT,hpos⟩ := formal_nested_invader B r hB S T hTS hne physicalS
  exact hpos.not_ge (losses i hiS hiT)

end
end Maths.SixSpeciesClassification.NestedFaceInvader
