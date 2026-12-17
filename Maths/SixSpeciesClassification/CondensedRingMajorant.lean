import Maths.SixSpeciesClassification.CondensedRingSpecialization

/-! A split bound for the product of crossing cofactor majorants.
Two comparisons suffice without expanding the square of a difference
or the product involving all complementary minors. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Matrix
noncomputable section

variable {R : Type*} [Fintype R]

/-- If the crossing majorant exceeds the diagonal product, bound its excess
by each factor separately. Only multiply the bounds after verifying that the
actual crossing cofactors are positive. -/
theorem ringCertificate_of_split {D : ℝ} {A B M : R → ℝ} (major : R → ℝ)
    (diag : ∀ i, 0 ≤ A i) (upper : ∀ i, B i ≤ major i) {l r : ℝ}
    (hl : (∏ i, major i) ≤ (∏ i, A i) + l) (hr : (∏ i, major i) ≤ (∏ i, A i) + r)
    (split : l * r = ∏ i, D * M i) : RingCertificate D A B M := by
  classical
  by_cases all : ∀ i, 0 < B i
  · by_cases easy : (∏ i, major i) ≤ ∏ i, A i
    · exact Or.inl ⟨major,upper,easy⟩
    have gain : (∏ i, B i) ≤ ∏ i, major i :=
      Finset.prod_le_prod₀ (fun i _ => (all i).le) (fun i _ => upper i)
    let gap := (∏ i, major i) - ∏ i, A i
    have positive : 0 < gap := sub_pos.mpr (lt_of_not_ge easy)
    have left : gap ≤ l := sub_le_iff_le_add.mpr (by rw [add_comm]; exact hl)
    have right : gap ≤ r := sub_le_iff_le_add.mpr (by rw [add_comm]; exact hr)
    refine Or.inr ⟨gap,sub_le_sub gain le_rfl,?_⟩
    rw [sq,← split]
    exact mul_le_mul left right positive.le (positive.le.trans left)
  · push Not at all
    obtain ⟨i,bad⟩ := all
    refine Or.inl ⟨fun t => max (B t) 0,fun _ => le_max_left _ _,?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right bad)]
    exact Finset.prod_nonneg fun j _ => diag j

end
end Maths.SixSpeciesClassification.CondensedReturns
