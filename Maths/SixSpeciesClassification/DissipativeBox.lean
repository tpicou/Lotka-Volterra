import Maths.SixSpeciesClassification.DissipativeBounds

/-! Inward rectangular boxes of arbitrary prescribed size for acyclic positive
interaction graphs. This supplies the coefficient-level input for truncation
and global-flow construction; eventual bounds are in DissipativeBounds. -/
namespace Maths.SixSpeciesClassification.DissipativeBox
open Maths.Counterexample DissipativeBounds
noncomputable section

def positiveInput (B : Interaction) (r U : State) (i : Fin 6) : ℝ :=
  r i + ∑ j ∈ Finset.univ.erase i, max (B i j) 0 * U j

private theorem input_congr_below (B : Interaction) (r U V : State)
    (rank : Fin 6 → ℕ) (hrank : PositiveRanked B rank) (i : Fin 6)
    (hUV : ∀ j, rank j < rank i → U j = V j) :
    positiveInput B r U i = positiveInput B r V i := by
  unfold positiveInput
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : 0 < B i j
  · rw [hUV j (hrank i j (Finset.mem_erase.mp hj).1 hp)]
  · simp [max_eq_right (le_of_not_gt hp)]

theorem layer_box (B : Interaction) (r lower : State) (rank : Fin 6 → ℕ)
    (hrank : PositiveRanked B rank) (hdiag : ∀ i, B i i < 0) (n : ℕ) :
    ∃ U : State, (∀ i, 0 < U i ∧ lower i ≤ U i) ∧
      ∀ i, rank i < n → positiveInput B r U i + B i i*U i ≤ -1 := by
  induction n with
  | zero =>
    refine ⟨fun i => max (lower i) 1, ?_, by simp⟩
    intro i
    exact ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), le_max_left _ _⟩
  | succ n ih =>
    obtain ⟨U,hU,hbound⟩ := ih
    let V : State := fun i => if rank i = n then
      max (U i) ((positiveInput B r U i+1)/(-B i i)) else U i
    have hUV (i : Fin 6) : U i ≤ V i := by
      dsimp [V]
      split_ifs
      · exact le_max_left _ _
      · rfl
    refine ⟨V, fun i => ⟨(hU i).1.trans_le (hUV i), (hU i).2.trans (hUV i)⟩, ?_⟩
    intro i hi
    have hsame : positiveInput B r V i = positiveInput B r U i := by
      apply input_congr_below B r V U rank hrank i
      intro j hj
      have hne : rank j ≠ n := by omega
      simp [V, hne]
    rw [hsame]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · have hne : rank i ≠ n := by omega
      simpa [V,hne] using hbound i hi
    · have hb : 0 < -B i i := neg_pos.mpr (hdiag i)
      have hv : (positiveInput B r U i+1)/(-B i i) ≤ V i := by
        simp only [V, hi, ite_true]
        exact le_max_right _ _
      have hh := (div_le_iff₀ hb).mp hv
      nlinarith

/-- One positive rectangle of any prescribed size has strictly inward
per-capita growth on every upper face of the nonnegative box. -/
theorem exists_inward_box (B : Interaction) (r lower : State) (rank : Fin 6 → ℕ)
    (hrank : PositiveRanked B rank) (hdiag : ∀ i, B i i < 0) :
    ∃ U : State, (∀ i, 0 < U i ∧ lower i ≤ U i) ∧
      ∀ z : State, (∀ j, 0 ≤ z j ∧ z j ≤ U j) →
        ∀ i, z i = U i → perCapita B r z i ≤ -1 := by
  obtain ⟨U,hU,hi⟩ := layer_box B r lower rank hrank hdiag (Finset.univ.sup rank+1)
  refine ⟨U,hU,?_⟩
  intro z hz i hzi
  have he : perCapita B r z i =
      (r i + ∑ j ∈ Finset.univ.erase i, B i j*z j) + B i i*z i := by
    unfold perCapita
    rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hb : perCapita B r z i ≤ positiveInput B r U i + B i i*U i := by
    rw [he,hzi]
    unfold positiveInput
    apply add_le_add _ le_rfl
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro j hj
    by_cases hp : 0 < B i j
    · rw [max_eq_left hp.le]
      exact mul_le_mul_of_nonneg_left (hz j).2 hp.le
    · rw [max_eq_right (le_of_not_gt hp), zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (hz j).1
  exact hb.trans (hi i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))))

end
end Maths.SixSpeciesClassification.DissipativeBox
