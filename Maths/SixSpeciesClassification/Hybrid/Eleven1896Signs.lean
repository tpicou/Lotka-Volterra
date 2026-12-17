import Maths.SixSpeciesClassification.Hybrid.Eleven1896Law

/-! The combined row forces occupancy of both 37 and 38. The lower
populations and row 2 then force a strict lower bound on the weight
of 42 and 43 together relative to the seven lower masks. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eleven1896
noncomputable section
set_option maxHeartbeats 4000000

namespace Law
variable {q : Data} (r : Law q)
include r

theorem lower_pos (hu : 0 < q.U5) : 0 < q.n ∧ 0 < q.τ ∧ 0 < q.L := by
  have ht := r.T_nonneg hu.le
  have left := add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg r.m0 r.α0)
    (mul_nonneg (add_nonneg r.o0 (mul_nonneg r.p0 r.l0)) ht)) hu
  have prod : 0 < q.n*q.τ := lt_of_lt_of_le left r.row5
  have tau : 0 < q.τ := by
    apply lt_of_mul_lt_mul_left _ r.n0
    rw [mul_zero]
    exact prod
  have n := (mul_pos_iff_of_pos_right tau).mp prod
  have nn := add_nonneg (add_nonneg (mul_nonneg r.g0 r.l0) (mul_nonneg r.f0 r.b0))
    (mul_nonneg (mul_nonneg r.f0 r.c0) r.l0)
  exact ⟨n,tau,add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos r.P_pos tau) (mul_nonneg r.W_nonneg hu.le))
    (mul_nonneg nn ht)⟩

theorem beta_pos : 0 < q.β := by
  by_contra h
  have be : q.β = 0 := le_antisymm (le_of_not_gt h) r.β0
  have ge : q.γ = 0 := by
    rcases r.γ0.eq_or_lt with eq | pos
    · exact eq.symm
    have row := r.row3
    rw [be,mul_zero,zero_add] at row
    exact False.elim ((not_lt_of_ge row) (mul_pos r.K_pos pos))
  have de : q.δ = 0 := by
    rcases r.δ0.eq_or_lt with eq | pos
    · exact eq.symm
    have row := r.row4
    rw [be,ge,add_zero,mul_zero] at row
    have left := add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.l0 r.X_nonneg)
    exact False.elim ((not_lt_of_ge row) (mul_pos left pos))
  have ha := r.mass
  rw [be,ge,de,add_zero,add_zero,add_zero] at ha
  have hu : 0 < q.U5 := by
    apply lt_of_mul_lt_mul_left _ r.e0
    rw [mul_zero]
    have h1 := r.row1
    rw [be,mul_zero,add_zero] at h1
    exact lt_of_lt_of_le ha h1
  have row := r.combined
  rw [ge,de,mul_zero,mul_zero,add_zero,add_zero] at row
  exact (not_lt_of_ge row) (r.lower_pos hu).2.2

theorem H_nonpos : q.H ≤ 0 := by
  by_contra h
  have pos := mul_pos (lt_of_not_ge h) r.beta_pos
  exact (not_lt_of_ge r.row3)
    (add_pos_of_pos_of_nonneg pos (mul_nonneg r.K_pos.le r.γ0))

theorem z_pos : 0 < q.z := by
  apply lt_of_mul_lt_mul_left _ r.k0
  rw [mul_zero]
  have h := r.H_nonpos
  unfold Data.H at h
  linarith only [h,r.i0,r.j0]

theorem z_gt_Z : q.Z < q.z := by
  apply lt_of_mul_lt_mul_left _ r.R_nonneg
  have left : q.R*q.Z ≤ q.j := by linarith only [r.r42_X,r.X_nonneg]
  have h := r.H_nonpos
  unfold Data.H at h
  have right : q.j < q.k*q.z := by linarith only [h,r.i0]
  have comp : q.k ≤ q.R := le_add_of_nonneg_left (mul_nonneg r.i0 r.e0)
  exact lt_of_le_of_lt left (lt_of_lt_of_le right
    (mul_le_mul_of_nonneg_right comp r.z_pos.le))

/-- Positive lower deficit is a consequence of saturation. It need not
hold for every individual lower mask. -/
theorem deficit_pos : 0 < q.U5 := by
  have left := add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.e0 r.z_pos.le)
  have pos := add_pos_of_nonneg_of_pos r.α0 (mul_pos left r.beta_pos)
  apply lt_of_mul_lt_mul_left _ r.e0
  rw [mul_zero]
  exact lt_of_lt_of_le pos r.row1

theorem alpha_pos : 0 < q.α := lt_of_lt_of_le r.deficit_pos r.u5

theorem coefficient42_pos : 0 < q.B+q.f*q.A := by
  rw [r.coefficient42]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos r.P_pos (r.live37 r.beta_pos))
      (mul_nonneg r.W_nonneg (sub_nonneg.mpr r.z_gt_Z.le)))
    (mul_nonneg (mul_nonneg r.f0 r.b0) (add_nonneg zero_le_one r.X_nonneg))

theorem coefficient38_neg : q.f*q.U*q.γ < 0 := by
  have lo := (r.lower_pos r.deficit_pos).2.2
  have hi := mul_nonneg r.coefficient42_pos.le r.δ0
  linarith only [lo,hi,r.combined]

theorem gamma_pos : 0 < q.γ := by
  rcases r.γ0.eq_or_lt with eq | pos
  · have neg := r.coefficient38_neg
    rw [← eq,mul_zero] at neg
    exact False.elim ((lt_irrefl _) neg)
  · exact pos

theorem v_lt_w : q.v < q.w := by
  have neg : q.f*q.U < 0 := by
    apply lt_of_mul_lt_mul_right _ r.γ0
    rw [zero_mul]
    exact r.coefficient38_neg
  have nn := mul_nonneg r.W_nonneg (sub_nonneg.mpr
    (le_trans r.y_nonpos r.z_pos.le))
  rw [r.coefficient38] at neg
  have diff : q.v-q.w < 0 := by
    apply lt_of_mul_lt_mul_left _ r.P_pos.le
    rw [mul_zero]
    linarith only [neg,nn]
  exact sub_neg.mp diff

theorem w_pos : 0 < q.w := lt_trans (r.live37 r.beta_pos) r.v_lt_w

/-- The lower average of population 2 is strictly smaller than v.
The same estimate also controls o in the final argument. -/
theorem population_bounds : q.S2 < q.α*q.v ∧ q.o < q.n*q.v := by
  have ht := r.T_nonneg r.deficit_pos.le
  have gap : 0 < (q.o+q.p*q.l)*q.T + q.α*(q.z+q.p) + q.U5 := by
    exact add_pos_of_nonneg_of_pos (add_nonneg
      (mul_nonneg (add_nonneg r.o0 (mul_nonneg r.p0 r.l0)) ht)
      (mul_nonneg r.α0 (add_nonneg r.z_pos.le r.p0))) r.deficit_pos
  have bound : q.α*q.o < q.n*(q.α*q.v-q.S2) := by
    calc
      _ < q.α*q.o + ((q.o+q.p*q.l)*q.T + q.α*(q.z+q.p) + q.U5) := lt_add_of_pos_right _ gap
      _ = (q.m*q.α+(q.o+q.p*q.l)*q.T+q.U5) + q.α*(q.z-q.m+q.o+q.p) := by ring
      _ ≤ q.n*q.τ + q.α*(q.z-q.m+q.o+q.p) := add_le_add r.row5 le_rfl
      _ = _ := by unfold Data.τ; rw [r.r37_z]; ring
  constructor
  · apply sub_pos.mp
    apply lt_of_mul_lt_mul_left _ r.n0
    rw [mul_zero]
    exact lt_of_le_of_lt (mul_nonneg r.α0 r.o0) bound
  · apply lt_of_mul_lt_mul_left _ r.α0
    calc
      _ < q.n*(q.α*q.v-q.S2) := bound
      _ ≤ q.n*(q.α*q.v) := mul_le_mul_of_nonneg_left (sub_le_self _ r.s2) r.n0
      _ = _ := by ring

/-- Comparing row 2 to the resident equation at 38 gives the strict
weighted comparison without dividing by h or δ. -/
theorem lower_comparison : q.U5 + q.α*q.y < (q.Z-q.y)*q.δ := by
  have sw : q.S2 < q.α*q.w :=
    lt_trans r.population_bounds.1 (mul_lt_mul_of_pos_left r.v_lt_w r.alpha_pos)
  have ht := r.T_nonneg r.deficit_pos.le
  have ng := mul_nonneg r.g0 (add_nonneg r.α0 (mul_nonneg r.l0 ht))
  have nf := mul_nonneg r.f0 (add_nonneg r.s0 r.a43)
  have wd := mul_nonneg r.w_pos.le r.δ0
  have eq : q.τ - q.f*(q.α-q.S0) + q.h*q.U5 + q.g*q.l*q.T + q.B*q.δ + q.f*q.A43 =
      (q.α*q.w-q.S2) + q.g*(q.α+q.l*q.T) + q.f*(q.S0+q.A43) + q.w*q.δ +
      q.h*(q.U5+q.α*q.y) - q.h*((q.Z-q.y)*q.δ) := by
    unfold Data.τ Data.B
    rw [r.r38_w]
    ring
  have row := r.row2
  rw [eq] at row
  apply lt_of_mul_lt_mul_left _ r.h0
  linarith only [row,sw,ng,nf,wd]

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.lower_pos, ``Law.beta_pos, ``Law.H_nonpos, ``Law.z_pos, ``Law.z_gt_Z, ``Law.deficit_pos, ``Law.alpha_pos, ``Law.coefficient42_pos, ``Law.coefficient38_neg, ``Law.gamma_pos, ``Law.v_lt_w, ``Law.w_pos, ``Law.population_bounds, ``Law.lower_comparison] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eleven1896
