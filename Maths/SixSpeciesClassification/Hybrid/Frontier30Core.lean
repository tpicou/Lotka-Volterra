import Maths.SixSpeciesClassification.Hybrid.Frontier30Bounds

/-! Common scalar exclusion for the three optional hosts 1952, 1041 and
1697. Lower faces have residents 3 and 4 and lack species 1. Their
aggregate deviations T and L have no assumed sign. Masks 37 and 38
have weights β and γ. Masks 42 and 43 share their 1, 3, 5 populations
and have combined weight δ. These are local coordinates, numbered
from zero, normalized by the positive equilibrium. -/
namespace Maths.SixSpeciesClassification.Hybrid.Frontier30
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

structure Data where
  a : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  h : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  n : ℝ
  o : ℝ
  p : ℝ
  ε : ℝ
  ν : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  S0 : ℝ
  S2 : ℝ
  A43 : ℝ
  T : ℝ
  L : ℝ
  D : ℝ
  u : ℝ
  v : ℝ
  z : ℝ
  w : ℝ
  y : ℝ
  X : ℝ
  Z : ℝ

namespace Data
variable (q : Data)

def R := q.i*q.e + q.k
def P := 1 + q.a*q.f
def W := q.h + q.f*q.d
def τ := q.α - q.S2
def U := 1 + q.a*(1-q.w) - q.d*q.y - q.c
def F := q.P - q.W*q.Z + q.f*q.c*q.X
def H := 1 + q.i + q.j + q.ν*(q.v-1) - q.k*q.z
def K := 1 + q.j + q.ν*(q.w-1) - q.R*q.y
def Q := q.D + q.α*q.y
def lowerSum := q.P*q.τ + q.W*q.D + q.f*q.c*q.T

end Data

/-- Actual formal resident equations on all masks, including those
of zero weight. Each strict feasibility condition is conditional on a
positive weight. No individual sign is required for a missing rate. -/
structure Law (q : Data) : Prop where
  a0 : 0 ≤ q.a
  c0 : 0 ≤ q.c
  d0 : 0 ≤ q.d
  e0 : 0 ≤ q.e
  f0 : 0 ≤ q.f
  h0 : 0 ≤ q.h
  i0 : 0 ≤ q.i
  j0 : 0 ≤ q.j
  k0 : 0 ≤ q.k
  l0 : 0 ≤ q.l
  m0 : 0 ≤ q.m
  n0 : 0 ≤ q.n
  o0 : 0 ≤ q.o
  p0 : 0 ≤ q.p
  ε0 : 0 ≤ q.ε
  ν0 : 0 ≤ q.ν
  α0 : 0 ≤ q.α
  β0 : 0 ≤ q.β
  γ0 : 0 ≤ q.γ
  δ0 : 0 ≤ q.δ
  cv : q.c*q.ν = 0
  pe : q.p*q.ε = 0
  mass : 0 < q.α + q.β + q.γ + q.δ
  s0 : 0 ≤ q.S0
  s2 : 0 ≤ q.S2
  a43 : 0 ≤ q.A43
  d_le : q.D ≤ q.α
  empty : q.α = 0 → q.D = 0 ∧ q.S2 = 0
  res3 : q.T + q.j*q.L = q.i*q.α + q.k*q.D - q.ν*q.τ
  res4 : q.L = q.l*q.T - q.ε*q.α
  r37_u : q.u = 1 + q.a*(1-q.v) - q.d*q.z - q.c
  r37_v : q.v = 1 - q.f + q.f*q.u - q.h*q.z
  r37_z : q.z = q.m + q.n*(q.v-1) - q.o - q.p
  r38_w : q.w = 1 - q.f - q.h*q.y
  r38_y : (1+q.m*q.e)*q.y = q.n*(q.w-1) - q.o - q.p
  r42_X : q.X = q.j - q.ν - q.R*q.Z
  r42_Z : (1+q.m*q.e)*q.Z = -q.n + q.o*q.X - q.p
  liveLower : 0 < q.α → 0 < q.α+q.T ∧ 0 < q.α+q.L
  live37 : 0 < q.β → 0 < q.u ∧ 0 < q.v
  live38 : 0 < q.γ → 0 < 1+q.e*q.y ∧ 0 < q.w
  live42 : 0 < q.δ → 0 < 1+q.X
  row0 : q.α-q.S0 + q.a*q.τ + q.d*q.D + q.c*q.T + q.U*q.γ +
    (1+q.a-q.d*q.Z+q.c*q.X)*q.δ - q.A43 ≤ 0
  row1 : q.α + (1+q.e*q.z)*q.β ≤ q.e*q.D
  row2 : q.τ - q.f*(q.α-q.S0) + q.h*q.D + (1-q.f-q.h*q.Z)*q.δ + q.f*q.A43 ≤ 0
  row3 : q.H*q.β + q.K*q.γ ≤ 0
  row4 : (1+q.l*q.X+q.ε*q.e*q.Z)*q.δ + (1-q.l-q.ε)*q.β + (1-q.l+q.ε*q.e*q.y)*q.γ ≤ 0
  row5 : q.D + q.m*q.α + q.o*q.T + q.p*q.L ≤ q.n*q.τ

namespace Law
variable {q : Data} (r : Law q)
include r

theorem R_nonneg : 0 ≤ q.R := add_nonneg (mul_nonneg r.i0 r.e0) r.k0

theorem P_pos : 0 < q.P := add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.a0 r.f0)

theorem W_nonneg : 0 ≤ q.W := add_nonneg r.h0 (mul_nonneg r.f0 r.d0)

theorem y_nonpos : q.y ≤ 0 := by
  have eq : (1+q.m*q.e+q.n*q.h)*q.y = -(q.n*q.f+q.o+q.p) := by
    calc
      _ = (1+q.m*q.e)*q.y + q.n*q.h*q.y := by ring
      _ = _ := by rw [r.r38_y,r.r38_w]; ring
  have hp := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.m0 r.e0)) (mul_nonneg r.n0 r.h0)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero,eq]
  exact neg_nonpos.mpr (add_nonneg (add_nonneg (mul_nonneg r.n0 r.f0) r.o0) r.p0)

theorem X_of_Z (hz : 0 < q.Z) : 0 < q.X := by
  have pos := mul_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.m0 r.e0)) hz
  apply lt_of_mul_lt_mul_left _ r.o0
  linarith only [r.r42_Z,pos,r.n0,r.p0]

theorem cX_nonneg : 0 ≤ q.c*q.X := by
  rcases le_or_gt q.Z 0 with hz | hz
  · have hz' := mul_nonpos_of_nonneg_of_nonpos r.R_nonneg hz
    rw [r.r42_X,mul_sub,mul_sub,r.cv,sub_zero]
    exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos r.c0 hz') (mul_nonneg r.c0 r.j0))
  · exact mul_nonneg r.c0 (r.X_of_Z hz).le

theorem combined : q.lowerSum + q.f*q.U*q.γ + q.F*q.δ ≤ 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos r.f0 r.row0
  unfold Data.lowerSum Data.F Data.P Data.W
  linarith only [h,r.row2]

theorem identity37 : q.P*q.v + q.W*q.z = q.P - q.f*q.c := by
  have h := r.r37_v
  rw [r.r37_u] at h
  unfold Data.P Data.W
  linarith only [h]

theorem identity38 : q.f*q.U = q.P*(q.v-q.w) + q.W*(q.z-q.y) := by
  have h := r.identity37
  have eq : q.P*(q.v-q.w) + q.W*(q.z-q.y) = q.P-q.f*q.c - q.P*q.w - q.W*q.y := by
    linarith only [h]
  rw [eq]
  unfold Data.U Data.P Data.W
  linarith only [r.r38_w]

theorem identityH : q.H =
    1+q.X+q.ν*q.v + q.i*(1+q.e*q.z) - q.R*(q.z-q.Z) := by
  rw [r.r42_X]
  unfold Data.H Data.R
  ring

theorem identityK : q.K = 1+q.X+q.ν*q.w + q.R*(q.Z-q.y) := by
  rw [r.r42_X]
  unfold Data.K
  ring

theorem z_from_H (h : q.H ≤ 0) : 0 < q.z :=
  Frontier30.z_pos r.P_pos r.W_nonneg r.ν0 r.k0 r.i0 r.j0 r.cv r.identity37 h

theorem z_ge_y (hb : 0 < q.β) (hg : 0 < q.γ) : q.y ≤ q.z := by
  have eq : (1+q.n*q.h)*(q.z-q.y) = q.m*(1+q.e*q.y)+q.n*q.f*q.u := by
    have a : q.n*q.v = q.n*(1-q.f+q.f*q.u-q.h*q.z) :=
      congrArg (fun t => q.n*t) r.r37_v
    have b : q.n*q.w = q.n*(1-q.f-q.h*q.y) := congrArg (fun t => q.n*t) r.r38_w
    linarith only [a,b,r.r37_z,r.r38_y]
  apply sub_nonneg.mp
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.n0 r.h0))
  rw [mul_zero,eq]
  exact add_nonneg (mul_nonneg r.m0 (r.live38 hg).1.le)
    (mul_nonneg (mul_nonneg r.n0 r.f0) (r.live37 hb).1.le)

/-- If β is positive, row 1 grows on 37, including when 38 is unused. -/
theorem growth37 (hb : 0 < q.β) : 0 < 1+q.e*q.z := by
  rcases r.γ0.eq_or_lt with eq | hg
  · have row := r.row3
    rw [← eq,mul_zero,add_zero] at row
    have h : q.H ≤ 0 := by
      apply le_of_mul_le_mul_right _ hb
      rwa [zero_mul]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.e0 (r.z_from_H h).le)
  · linarith only [(r.live38 hg).1,mul_le_mul_of_nonneg_left (r.z_ge_y hb hg) r.e0]

theorem D_pos_of_alpha (ha : 0 < q.α) : 0 < q.D := by
  have b : 0 ≤ (1+q.e*q.z)*q.β := by
    rcases r.β0.eq_or_lt with eq | hb
    · rw [← eq,mul_zero]
    · exact (mul_pos (r.growth37 hb) hb).le
  apply lt_of_mul_lt_mul_left _ r.e0
  rw [mul_zero]
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg ha b) r.row1

theorem D_nonneg : 0 ≤ q.D := by
  rcases r.α0.eq_or_lt with eq | ha
  · exact (r.empty eq.symm).1.ge
  · exact (r.D_pos_of_alpha ha).le

theorem lower_info : 0 ≤ q.c*q.T ∧ (0 < q.D → 0 < q.τ) :=
  Frontier30.lower r.i0 r.j0 r.k0 r.l0 r.m0 r.n0 r.o0 r.p0 r.c0 r.ε0 r.ν0 r.α0
    r.D_nonneg r.cv r.pe r.res3 r.res4 r.row5

theorem tau_nonneg : 0 ≤ q.τ := by
  rcases r.α0.eq_or_lt with eq | ha
  · rw [Data.τ,(r.empty eq.symm).2,sub_zero]
    exact r.α0
  · exact (r.lower_info.2 (r.D_pos_of_alpha ha)).le

theorem lower_nonneg : 0 ≤ q.lowerSum := by
  unfold Data.lowerSum
  rw [mul_assoc q.f q.c]
  exact add_nonneg (add_nonneg (mul_nonneg r.P_pos.le r.tau_nonneg)
    (mul_nonneg r.W_nonneg r.D_nonneg)) (mul_nonneg r.f0 r.lower_info.1)

theorem lower_pos (ha : 0 < q.α) : 0 < q.lowerSum := by
  unfold Data.lowerSum
  rw [mul_assoc q.f q.c]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos r.P_pos (r.lower_info.2 (r.D_pos_of_alpha ha)))
      (mul_nonneg r.W_nonneg r.D_nonneg)) (mul_nonneg r.f0 r.lower_info.1)

theorem Z_of_F (h : q.F ≤ 0) : 0 < q.Z := by
  have pos := mul_nonneg r.f0 r.cX_nonneg
  unfold Data.F at h
  apply lt_of_mul_lt_mul_left _ r.W_nonneg
  linarith only [r.P_pos,h,pos]

theorem K_pos (hg : 0 < q.γ) : 0 < q.K := by
  by_contra! bad
  have neg : q.ν*(q.w-1) < 0 := by
    unfold Data.K at bad
    linarith only [bad,r.j0,mul_nonpos_of_nonneg_of_nonpos r.R_nonneg r.y_nonpos]
  have c : q.c = 0 := by
    rcases mul_eq_zero.mp r.cv with h | h
    · exact h
    · rw [h,zero_mul] at neg
      exact False.elim (lt_irrefl _ neg)
  have w : q.w < 1 := by
    by_contra! ge
    exact neg.not_ge (mul_nonneg r.ν0 (sub_nonneg.mpr ge))
  have f : 0 < q.f := by
    linarith only [w,r.r38_w,mul_nonpos_of_nonneg_of_nonpos r.h0 r.y_nonpos]
  have u : 0 < q.U := by
    rw [Data.U,c]
    linarith only [mul_nonneg r.a0 (sub_nonneg.mpr w.le),
      mul_nonpos_of_nonneg_of_nonpos r.d0 r.y_nonpos]
  have hf : q.F ≤ 0 := by
    by_contra! pos
    exact r.combined.not_gt (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos r.lower_nonneg (mul_pos (mul_pos f u) hg))
      (mul_nonneg pos.le r.δ0))
  have z := r.Z_of_F hf
  have h1 := add_pos one_pos (r.X_of_Z z)
  have h2 := mul_nonneg r.ν0 (r.live38 hg).2.le
  have h3 := mul_nonneg r.R_nonneg (sub_nonneg.mpr (le_trans r.y_nonpos z.le))
  rw [r.identityK] at bad
  exact bad.not_gt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 h2) h3)

theorem beta_pos : 0 < q.β := by
  by_contra! bad
  have be := le_antisymm bad r.β0
  have ge : q.γ = 0 := by
    rcases r.γ0.eq_or_lt with eq | hg
    · exact eq.symm
    have h := r.row3
    rw [be,mul_zero,zero_add] at h
    exact (h.not_gt (mul_pos (r.K_pos hg) hg)).elim
  have h := r.combined
  rw [ge,mul_zero,add_zero] at h
  rcases r.δ0.eq_or_lt with eq | hd
  · have ha : 0 < q.α := by linarith only [r.mass,be,ge,eq]
    rw [← eq,mul_zero,add_zero] at h
    exact h.not_gt (r.lower_pos ha)
  · have f : q.F ≤ 0 := by
      apply le_of_mul_le_mul_right _ hd
      rw [zero_mul]
      linarith only [h,r.lower_nonneg]
    have hz := r.Z_of_F f
    have row := r.row4
    rw [be,ge,mul_zero,mul_zero,add_zero,add_zero] at row
    exact row.not_gt (mul_pos (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.l0 (r.X_of_Z hz).le))
      (mul_nonneg (mul_nonneg r.ε0 r.e0) hz.le)) hd)

theorem H_nonpos : q.H ≤ 0 := by
  have k : 0 ≤ q.K*q.γ := by
    rcases r.γ0.eq_or_lt with eq | hg
    · rw [← eq,mul_zero]
    · exact (mul_pos (r.K_pos hg) hg).le
  apply le_of_mul_le_mul_right _ r.beta_pos
  rw [zero_mul]
  linarith only [r.row3,k]

theorem z_strict : 0 < q.z := r.z_from_H r.H_nonpos

theorem D_strict : 0 < q.D := by
  apply lt_of_mul_lt_mul_left _ r.e0
  rw [mul_zero]
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos r.α0
    (mul_pos (r.growth37 r.beta_pos) r.beta_pos)) r.row1

theorem alpha_pos : 0 < q.α := lt_of_lt_of_le r.D_strict r.d_le

theorem z_gt_Z : q.Z < q.z := by
  by_contra! ge
  have hx := r.X_of_Z (lt_of_lt_of_le r.z_strict ge)
  have hv := mul_nonneg r.ν0 (r.live37 r.beta_pos).2.le
  have hi := mul_nonneg r.i0 (r.growth37 r.beta_pos).le
  have hr := mul_nonpos_of_nonneg_of_nonpos r.R_nonneg (sub_nonpos.mpr ge)
  linarith only [r.H_nonpos,r.identityH,hx,hv,hi,hr]

theorem F_bound : q.P*q.v ≤ q.F := by
  have c := mul_nonneg r.f0 (add_nonneg r.c0 r.cX_nonneg)
  have d := mul_nonneg r.W_nonneg (sub_nonneg.mpr r.z_gt_Z.le)
  unfold Data.F
  linarith only [r.identity37,c,d]

theorem mass_bound : q.v*q.δ < (q.w-q.v)*q.γ := by
  have h1 := mul_le_mul_of_nonneg_right r.F_bound r.δ0
  have h2 := mul_nonneg (mul_nonneg r.W_nonneg
    (sub_nonneg.mpr (le_trans r.y_nonpos r.z_strict.le))) r.γ0
  have h := r.combined
  rw [r.identity38] at h
  apply lt_of_mul_lt_mul_left _ r.P_pos.le
  linarith only [h,h1,h2,r.lower_pos r.alpha_pos]

theorem gamma_pos : 0 < q.γ := by
  rcases r.γ0.eq_or_lt with eq | hg
  · have h := r.mass_bound
    rw [← eq,mul_zero] at h
    exact (h.not_ge (mul_nonneg (r.live37 r.beta_pos).2.le r.δ0)).elim
  · exact hg

theorem v_lt_w : q.v < q.w := by
  have h := lt_of_le_of_lt (mul_nonneg (r.live37 r.beta_pos).2.le r.δ0) r.mass_bound
  exact sub_pos.mp ((mul_pos_iff_of_pos_right r.gamma_pos).mp h)

theorem weight_one : (q.z-q.y)*q.β < q.Q := by
  have h := (r.live38 r.gamma_pos).1
  have a := mul_pos r.alpha_pos h
  have b := mul_pos h r.beta_pos
  unfold Data.Q
  apply lt_of_mul_lt_mul_left _ r.e0
  linarith only [r.row1,a,b]

theorem Q_pos : 0 < q.Q :=
  lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr (r.z_ge_y r.beta_pos r.gamma_pos)) r.β0) r.weight_one

theorem lower_five : q.o*(q.α+q.T) < q.n*(q.α*q.v-q.S2) := by
  have eq : q.α*q.z = q.α*(q.m+q.n*(q.v-1)-q.o-q.p) :=
    congrArg (fun t => q.α*t) r.r37_z
  have az := mul_pos r.alpha_pos r.z_strict
  have p := mul_nonneg r.p0 (r.liveLower r.alpha_pos).2.le
  have h := r.row5
  unfold Data.τ at h
  linarith only [h,eq,az,p,r.D_strict]

theorem population : q.S2 < q.α*q.v := by
  have pos := lt_of_le_of_lt (mul_nonneg r.o0 (r.liveLower r.alpha_pos).1.le) r.lower_five
  apply lt_of_mul_lt_mul_left _ r.n0
  linarith only [pos]

theorem lower_comparison : q.Q < (q.Z-q.y)*q.δ := by
  have eq : q.α*q.w = q.α*(1-q.f-q.h*q.y) := congrArg (fun t => q.α*t) r.r38_w
  have rise := mul_lt_mul_of_pos_left r.v_lt_w r.alpha_pos
  have eqδ : q.w*q.δ = (1-q.f-q.h*q.y)*q.δ := congrArg (fun t => t*q.δ) r.r38_w
  have h := r.row2
  unfold Data.τ at h
  unfold Data.Q
  apply lt_of_mul_lt_mul_left _ r.h0
  linarith only [h,eq,eqδ,rise,r.population,mul_nonneg r.f0 r.s0,
    mul_nonneg r.f0 r.a43,mul_nonneg (r.live38 r.gamma_pos).2.le r.δ0]

theorem Z_gt_y : q.y < q.Z := by
  apply lt_of_mul_lt_mul_right _ r.δ0
  linarith only [r.lower_comparison,r.Q_pos]

theorem delta_pos : 0 < q.δ :=
  (mul_pos_iff_of_pos_left (sub_pos.mpr r.Z_gt_y)).mp (lt_trans r.Q_pos r.lower_comparison)

theorem weight_three : (q.Z-q.y)*(q.β+q.γ) < (q.z-q.y)*q.β := by
  have h := r.row3
  rw [r.identityH,r.identityK] at h
  have pos := mul_pos (r.live42 r.delta_pos) (add_pos r.beta_pos r.gamma_pos)
  have u := mul_nonneg (mul_nonneg r.ν0 (r.live37 r.beta_pos).2.le) r.β0
  have v := mul_nonneg (mul_nonneg r.ν0 (r.live38 r.gamma_pos).2.le) r.γ0
  have t := mul_nonneg (mul_nonneg r.i0 (r.growth37 r.beta_pos).le) r.β0
  apply lt_of_mul_lt_mul_left _ r.R_nonneg
  linarith only [h,pos,u,v,t]

theorem dominance : q.β + q.γ < q.δ := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr r.Z_gt_y.le)
  exact lt_trans r.weight_three (lt_trans r.weight_one r.lower_comparison)

theorem upper_four : q.α*(1+q.X) < 2*(q.α+q.T) := by
  have live := r.liveLower r.alpha_pos
  have a := (r.live38 r.gamma_pos).1
  have b : 0 < 1 + q.e*q.Z := by
    linarith only [a,mul_le_mul_of_nonneg_left r.Z_gt_y.le r.e0]
  exact Frontier30.row_four r.alpha_pos r.β0 r.γ0 r.dominance live.1 live.2
    r.res4 r.l0 r.ε0 a b r.row4

end Law

/-- No saturated mean is possible for any nonzero feasible mixture
satisfying the grouped scalar equations. Transfer from the original
matrix, and coverage outside the allowed masks, are separate steps. -/
theorem excludes {q : Data} (r : Law q) : False := by
  have lt : q.o*(q.α+q.T) < q.n*(q.α*q.v) :=
    lt_of_lt_of_le r.lower_five (mul_le_mul_of_nonneg_left (sub_le_self _ r.s2) r.n0)
  exact finish r.alpha_pos r.β0 r.γ0 r.m0 r.e0 r.n0 r.o0 r.dominance
    (r.live37 r.beta_pos).2 r.Z_gt_y r.r38_y r.r42_Z lt r.upper_four r.mass_bound.le

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.R_nonneg, ``Law.P_pos, ``Law.W_nonneg, ``Law.y_nonpos, ``Law.X_of_Z, ``Law.cX_nonneg, ``Law.combined, ``Law.identity37, ``Law.identity38, ``Law.identityH, ``Law.identityK, ``Law.z_from_H, ``Law.z_ge_y, ``Law.growth37, ``Law.D_pos_of_alpha, ``Law.D_nonneg, ``Law.lower_info, ``Law.tau_nonneg, ``Law.lower_nonneg, ``Law.lower_pos, ``Law.Z_of_F, ``Law.K_pos, ``Law.beta_pos, ``Law.H_nonpos, ``Law.z_strict, ``Law.D_strict, ``Law.alpha_pos, ``Law.z_gt_Z, ``Law.F_bound, ``Law.mass_bound, ``Law.gamma_pos, ``Law.v_lt_w, ``Law.weight_one, ``Law.Q_pos, ``Law.lower_five, ``Law.population, ``Law.lower_comparison, ``Law.Z_gt_y, ``Law.delta_pos, ``Law.weight_three, ``Law.dominance, ``Law.upper_four, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Frontier30
