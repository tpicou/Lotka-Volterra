import Maths.SixSpeciesClassification.Hybrid.Eleven1896Signs

/-! Combining rows 1 and 3 with the comparison from row 2 forces the
combined weight on masks 42 and 43 to exceed those of 37 and 38 combined. Row 4 and
the two upper resident equations for species 5 then contradict the
cancellation of rows 0 and 2. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eleven1896
noncomputable section
set_option maxHeartbeats 4000000

namespace Law
variable {q : Data} (r : Law q)
include r

/-- The actual population 1 on mask 38 makes the margin strict even
when lower masks carrying species 5 contribute positive weight. -/
theorem weight_one : (q.z-q.y)*q.β < q.U5 + q.α*q.y := by
  have live := (r.live38 r.gamma_pos).1
  have first : q.e*(q.z-q.y) < 1+q.e*q.z := by
    rw [mul_sub]
    linarith only [live]
  apply lt_of_mul_lt_mul_left _ r.e0
  calc
    _ = q.e*(q.z-q.y)*q.β := by ring
    _ < (1+q.e*q.z)*q.β := mul_lt_mul_of_pos_right first r.beta_pos
    _ ≤ q.e*q.U5 - q.α := by linarith only [r.row1]
    _ < q.e*q.U5 - q.α + q.α*(1+q.e*q.y) := lt_add_of_pos_right _ (mul_pos r.alpha_pos live)
    _ = _ := by ring

theorem Z_gt_y : q.y < q.Z := by
  have first := mul_pos (sub_pos.mpr (lt_of_le_of_lt r.y_nonpos r.z_pos)) r.beta_pos
  have prod := lt_trans first (lt_trans r.weight_one r.lower_comparison)
  apply sub_pos.mp
  apply lt_of_mul_lt_mul_right _ r.δ0
  rw [zero_mul]
  exact prod

theorem weight_three : (q.Z-q.y)*(q.β+q.γ) < (q.z-q.y)*q.β := by
  have eq : q.H*q.β + q.K*q.γ =
      q.R*((q.Z-q.y)*(q.β+q.γ)) + (1+q.X)*(q.β+q.γ) +
      q.i*(1+q.e*q.z)*q.β - q.R*((q.z-q.y)*q.β) := by
    unfold Data.H Data.K
    rw [r.r42_X]
    unfold Data.R
    ring
  have pos := mul_pos (add_pos_of_pos_of_nonneg one_pos r.X_nonneg)
    (add_pos r.beta_pos r.gamma_pos)
  have nn := mul_nonneg (mul_nonneg r.i0
    (add_nonneg zero_le_one (mul_nonneg r.e0 r.z_pos.le))) r.β0
  have row := r.row3
  rw [eq] at row
  apply lt_of_mul_lt_mul_left _ r.R_nonneg
  linarith only [row,pos,nn]

theorem dominance : q.β + q.γ < q.δ := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr r.Z_gt_y.le)
  exact lt_trans r.weight_three (lt_trans r.weight_one r.lower_comparison)

theorem X_lt_one : q.X < 1 := by
  by_contra h
  have bound := mul_le_mul_of_nonneg_left (le_of_not_gt h) r.l0
  have coeff : q.l-1 < 1 + q.l*q.X := by linarith only [bound]
  have pos := add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.l0 r.X_nonneg)
  have first := mul_lt_mul_of_pos_right coeff (add_pos r.beta_pos r.gamma_pos)
  exact (not_lt_of_ge r.row4) (lt_trans first (mul_lt_mul_of_pos_left r.dominance pos))

theorem w_lt_twice : q.w < 2*q.v := by
  have eq : (1+q.m*q.e)*(q.Z-q.y) = q.o*(1+q.X)-q.n*q.w := by
    rw [mul_sub,r.r42_Z,r.r38_y]
    ring
  have pos := mul_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.m0 r.e0))
    (sub_pos.mpr r.Z_gt_y)
  rw [eq] at pos
  have bound : 1 + q.X ≤ (2 : ℝ) := by linarith only [r.X_lt_one]
  apply lt_of_mul_lt_mul_left _ r.n0
  calc
    _ < q.o*(1+q.X) := sub_pos.mp pos
    _ ≤ q.o*2 := mul_le_mul_of_nonneg_left bound r.o0
    _ < q.n*q.v*2 := mul_lt_mul_of_pos_right r.population_bounds.2 (by positivity)
    _ = _ := by ring

theorem weighted_pos : 0 < (q.v-q.w)*q.γ + q.v*q.δ := by
  have gt : q.γ < q.δ := lt_of_le_of_lt (le_add_of_nonneg_left r.β0) r.dominance
  have pp := mul_pos (sub_pos.mpr r.w_lt_twice) r.gamma_pos
  have qq := mul_pos (r.live37 r.beta_pos) (sub_pos.mpr gt)
  calc
    _ < (2*q.v-q.w)*q.γ + q.v*(q.δ-q.γ) := add_pos pp qq
    _ = _ := by ring

end Law

/-- A nonempty mixture supported on 24,25,28,29,37,38,42,43,56,57,60 cannot
simultaneously have nonpositive growth in all six rows. The reduction
of a concrete matrix to these scalar hypotheses is separate. -/
theorem excludes {q : Data} (r : Law q) : False := by
  have lo := (r.lower_pos r.deficit_pos).2.2
  have core := mul_pos r.P_pos r.weighted_pos
  have ny := mul_nonneg (mul_nonneg r.W_nonneg
    (sub_nonneg.mpr (le_trans r.y_nonpos r.z_pos.le))) r.γ0
  have nz := mul_nonneg (mul_nonneg r.W_nonneg (sub_nonneg.mpr r.z_gt_Z.le)) r.δ0
  have nx := mul_nonneg (mul_nonneg (mul_nonneg r.f0 r.b0)
    (add_nonneg zero_le_one r.X_nonneg)) r.δ0
  apply (not_lt_of_ge r.combined)
  calc
    _ < q.L + q.P*((q.v-q.w)*q.γ+q.v*q.δ) +
        q.W*(q.z-q.y)*q.γ + q.W*(q.z-q.Z)*q.δ + q.f*q.b*(1+q.X)*q.δ :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos lo core) ny) nz) nx
    _ = _ := by rw [r.coefficient38,r.coefficient42]; ring

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.weight_one, ``Law.Z_gt_y, ``Law.weight_three, ``Law.dominance, ``Law.X_lt_one, ``Law.w_lt_twice, ``Law.weighted_pos, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eleven1896
