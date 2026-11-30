import Maths.SixSpeciesClassification.ProfileACompactFlow

/-! Constructed original LV solutions for profile A, including the classical
derivative at time zero. The compact semiflow's constant negative extension
is not used as a differentiable solution across zero. -/
namespace Maths.SixSpeciesClassification.ProfileAFlowExistence
open Maths.Counterexample Set
open ProfileACompactFlow
noncomputable section

/-- Positive-arc ranking and negative self-interactions construct an actual
global nonnegative forward solution from every nonnegative state. -/
theorem exists_ranked_solution (B : Interaction) (r z : State) (rank : Fin 6 → ℕ)
    (hrank : DissipativeBounds.PositiveRanked B rank) (hdiag : ∀ i, B i i < 0)
    (hz : ∀ i, 0 ≤ z i) :
    ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ ∀ t ≥ 0, ∀ i, 0 ≤ x t i := by
  obtain ⟨U,hU,hinward⟩ := DissipativeBox.exists_inward_box B r z rank hrank hdiag
  obtain ⟨flow,K,hflow,hLip⟩ := CompactBoxFlow.box_solutions
    (vectorField B r) (smooth_vectorField B r) U (fun i => (hU i).1.le)
    (by intro y hy i hi; simp [vectorField,hi])
    (by
      intro y hy i hi
      apply mul_nonpos_of_nonneg_of_nonpos (hy.1 i)
      exact (hinward y (fun j => ⟨hy.1 j,hy.2 j⟩) i hi).trans (by norm_num))
  have hzU : z ∈ Icc 0 U := ⟨hz,fun i => (hU i).2⟩
  exact ⟨flow z,(hflow z hzU).1,(solution_iff B r _).mpr (hflow z hzU).2.1,
    fun t ht i => ((hflow z hzU).2.2 t ht).1 i⟩

/-- Every positive initial state for an arbitrary original profile A
realization has an actual global positive solution of its original equations. -/
theorem exists_positive_solution (B : Interaction) (r z : State)
    (hB : ProfileARealization.RealizesCanonical B) (hz : ∀ i, 0 < z i) :
    ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ ∀ t ≥ 0, ∀ i, 0 < x t i := by
  obtain ⟨x,hx0,hx,hxn⟩ := exists_ranked_solution B r z ProfileADissipative.rank
    (ProfileADissipative.realization_positive_ranked B hB)
    (ProfileARealization.diagonal_negative B hB) (fun i => (hz i).le)
  refine ⟨x,hx0,hx,DissipativeBounds.solution_positive B r x hx ?_⟩
  simpa only [hx0] using hz

/-- Uniqueness concerns nonnegative time only: negative extensions of a
forward solution are unrestricted by the original solution definition. -/
theorem solution_unique (B : Interaction) (r : State) {x y : ℝ → State}
    (hx : Solution B r x) (hy : Solution B r y) (h0 : x 0 = y 0) :
    ∀ t ≥ 0, x t = y t := by
  intro t ht
  exact CompactBoxFlow.forward_unique (vectorField B r) (smooth_vectorField B r)
    ((solution_iff B r x).mp hx) ((solution_iff B r y).mp hy) h0 ht

end
end Maths.SixSpeciesClassification.ProfileAFlowExistence
