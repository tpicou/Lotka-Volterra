import Maths.SixSpeciesClassification.ProfileAUVWExclusion

set_option autoImplicit false

namespace Maths.SixSpeciesClassification.ProfileAUVWSource35

open ProfileAUVWExclusion ProfileAUVWExclusion.Parameters

/-- Resident identities for the displayed support35. Only the population
inequalities used by the proof are retained. -/
structure Source (p : Parameters) (A : State) : Prop where
  A1 : 0 < A 1
  A2 : A 2 = 0
  A3 : A 3 = 0
  A4 : A 4 = 0
  a0 : growth p A 0 = 0
  a1 : growth p A 1 = 0
  a5 : growth p A 5 = 0

/-- Any resident average of terminals44/46 satisfies these actual equations. -/
structure Terminal (p : Parameters) (C : State) : Prop where
  C0 : C 0 = 0
  C2 : 0 < C 2
  C3 : 0 < C 3
  C4 : C 4 = 0
  c2 : growth p C 2 = 0
  c3 : growth p C 3 = 0
  c5 : growth p C 5 = 0

/-- The actual resident equations of the mandatory displayed support57. -/
structure Last (p : Parameters) (D : State) : Prop where
  D1 : D 1 = 0
  D2 : D 2 = 0
  D3 : 0 ≤ D 3
  D4 : 0 ≤ D 4
  d0 : growth p D 0 = 0
  d3 : growth p D 3 = 0
  d4 : growth p D 4 = 0
  d5 : growth p D 5 = 0

/-- This condition is required of support53 only when its weight is positive. -/
structure Optional (p : Parameters) (E : State) : Prop where
  E1 : E 1 = 0
  E2 : 0 ≤ E 2
  E3 : E 3 = 0
  E4 : 0 ≤ E 4
  e0 : growth p E 0 = 0
  e2 : growth p E 2 = 0
  e5 : growth p E 5 = 0

/-- The resident57 equations force positive missing-species2 growth for all
nonnegative optional coefficients. No invasion sign is assumed. -/
theorem last_positive (p : Parameters) (hp : Positive p) (D : State)
    (hD : Last p D) : 0 < growth p D 2 := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  let J := p.k+p.i*p.j*p.l+p.j*p.w
  let N := (base p).N+p.j*p.w*(p.c*(1+p.f*p.h)+p.g*p.u)
  have hden : 0 < 1+p.b*p.j+p.c*J := by dsimp [J]; positivity
  have hN : 0 < N := by
    dsimp [N,base,ProfileAUVExclusion.Parameters.N,ProfileAUVExclusion.Parameters.H]
    positivity
  have h0 := hD.d0; have h3 := hD.d3; have h4 := hD.d4; have h5 := hD.d5
  simp only [growth,Matrix.cons_val,hD.D1,hD.D2,mul_zero] at h0 h3 h4 h5
  have hdelta : (1+p.b*p.j+p.c*J)*(D 0-1)=p.c*p.l*p.h-p.a-p.u := by
    dsimp [J]
    linear_combination -h0-p.c*h5+p.c*p.l*h3+(p.b+p.c*p.w+p.c*p.l*p.i)*h4
  have hrate : growth p D 2 = p.H-(p.f*p.i*p.j+p.g*J)*(D 0-1) := by
    dsimp [growth,H,J]
    simp only [hD.D2]
    linear_combination (p.f+p.g*p.l)*h3-p.g*h5+(p.i*(p.f+p.g*p.l)+p.g*p.w)*h4
  have hid : (1+p.b*p.j+p.c*J)*growth p D 2=N+p.a*(p.f*p.i*p.j+p.g*J) := by
    dsimp [N,base,ProfileAUVExclusion.Parameters.N,ProfileAUVExclusion.Parameters.H,H,J] at *
    linear_combination (1+p.b*p.j+p.c*(p.k+p.i*p.j*p.l+p.j*p.w))*hrate -
      (p.f*p.i*p.j+p.g*(p.k+p.i*p.j*p.l+p.j*p.w))*hdelta
  exact (mul_pos_iff_of_pos_left hden).mp (hid ▸ (by dsimp [J]; positivity))

/-- Comparing rows2,5,1 gives strict growth1 at any nonnegative resident5
point with species1 absent and nonnegative growth2. -/
theorem positive_first_rate (p : Parameters) (hp : Positive p) (A X : State)
    (hA : Source p A) (hA2 : growth p A 2 < 0)
    (hX1 : X 1 = 0) (hX2 : 0 ≤ X 2) (hX3 : 0 ≤ X 3) (hX4 : 0 ≤ X 4)
    (hx5 : growth p X 5 = 0) (hx2 : 0 ≤ growth p X 2) :
    0 < growth p X 1 := by
  have hid2 : p.g*(X 5-A 5)=growth p X 2-growth p A 2+X 2+p.f*X 3 := by
    simp only [growth,Matrix.cons_val,hA.A2,hA.A3,mul_zero]
    ring
  have hZ : 0 < X 5-A 5 := by
    have hprod := mul_nonneg (le_of_lt hp.f) hX3
    have hright : 0 < growth p X 2-growth p A 2+X 2+p.f*X 3 := by
      linarith only [hx2,hA2,hX2,hprod]
    exact (mul_pos_iff_of_pos_left hp.g).mp (hid2 ▸ hright)
  have ha5:=hA.a5
  simp only [growth,Matrix.cons_val,hA.A3,hA.A4,mul_zero] at ha5 hx5
  have hid5 : p.k*(A 0-X 0)=(X 5-A 5)+p.l*X 3+p.w*X 4 := by
    linear_combination hx5-ha5
  have hT : 0 < A 0-X 0 := by
    have h3:=mul_nonneg (le_of_lt hp.l) hX3
    have h4:=mul_nonneg hp.w hX4
    have hright : 0 < (X 5-A 5)+p.l*X 3+p.w*X 4 := by
      linarith only [hZ,h3,h4]
    exact (mul_pos_iff_of_pos_left hp.k).mp (hid5 ▸ hright)
  have ha1:=hA.a1
  simp only [growth,Matrix.cons_val,hA.A2,mul_zero] at ha1
  have hid1 : growth p X 1=p.d*(A 0-X 0)+A 1+p.e*X 2+p.v*(X 5-A 5) := by
    simp only [growth,Matrix.cons_val,hX1]
    linear_combination ha1
  have hd:=mul_pos hp.d hT
  have he:=mul_nonneg (le_of_lt hp.e) hX2
  have hv:=mul_nonneg hp.v (le_of_lt hZ)
  linarith only [hid1,hd,hA.A1,he,hv]

private theorem terminal_positive (p : Parameters) (hp : Positive p) (A C : State)
    (hA : Source p A) (hC : Terminal p C) (hA2 : growth p A 2 < 0)
    (hC0 : growth p C 0 ≤ 0) : 0 < growth p C 1 := by
  have hneg : p.g*(A 5-1)=growth p A 2-1-p.f := by
    simp only [growth,Matrix.cons_val,hA.A2,hA.A3,mul_zero]
    ring
  have hA5 : A 5 < 1 := by
    have : p.g*(A 5-1)<0 := by linarith only [hneg,hA2,hp.f]
    nlinarith only [this,hp.g]
  have ha5:=hA.a5
  simp only [growth,Matrix.cons_val,hA.A3,hA.A4,mul_zero] at ha5
  have hA0 : 0 < A 0 := by
    have hpos : 0 < p.k*A 0 := by linarith only [ha5,hA5,hp.k,hp.l,hp.w]
    exact (mul_pos_iff_of_pos_left hp.k).mp hpos
  have hc2:=hC.c2
  simp only [growth,Matrix.cons_val] at hc2
  have hid2 : p.g*(C 5-A 5)=C 2+p.f*C 3-growth p A 2 := by
    simp only [growth,Matrix.cons_val,hA.A2,hA.A3,mul_zero]
    linear_combination hc2
  have hZ : 0 < C 5-A 5 := by
    have hprod:=mul_pos hp.f hC.C3
    have hright : 0 < C 2+p.f*C 3-growth p A 2 := by
      linarith only [hC.C2,hprod,hA2]
    exact (mul_pos_iff_of_pos_left hp.g).mp (hid2 ▸ hright)
  have ha0:=hA.a0; have ha1:=hA.a1
  simp only [growth,Matrix.cons_val,hA.A2,hA.A4,mul_zero] at ha0 ha1
  have hid1 : p.a*growth p C 1=(1+p.a*p.d)*A 0+(p.a*p.e+p.u)*C 2+
      (p.c+p.a*p.v)*(C 5-A 5)-growth p C 0 := by
    simp only [growth,Matrix.cons_val,hC.C0,hC.C4,mul_zero]
    linear_combination ha0+p.a*ha1
  have hfirst:=mul_pos (add_pos zero_lt_one (mul_pos hp.a hp.d)) hA0
  have hsecond:=mul_pos (add_pos_of_pos_of_nonneg (mul_pos hp.a hp.e) hp.u) hC.C2
  have hthird:=mul_pos (add_pos_of_pos_of_nonneg hp.c (mul_nonneg (le_of_lt hp.a) hp.v)) hZ
  have hright : 0 < (1+p.a*p.d)*A 0+(p.a*p.e+p.u)*C 2+
      (p.c+p.a*p.v)*(C 5-A 5)-growth p C 0 := by
    linarith only [hfirst,hsecond,hthird,hC0]
  exact (mul_pos_iff_of_pos_left hp.a).mp (hid1 ▸ hright)

/-- Full six-row saturation is impossible for source35, a terminal44/46
average, mandatory57, and optional53. No assumptions on the optional point
are needed when its weight is zero; every missing growth sign is derived. -/
theorem no_saturated (p : Parameters) (hp : Positive p) (A C D E : State)
    (hA : Source p A) (hC : Terminal p C) (hD : Last p D)
    (α γ η β : ℝ) (ha : 0 < α) (hc : 0 < γ) (hd : 0 < η) (hb : 0 ≤ β)
    (hE : 0 < β → Optional p E)
    (hsat : ∀ i, α*growth p A i+γ*growth p C i+
      η*growth p D i+β*growth p E i ≤ 0) : False := by
  have hE0 : β*growth p E 0=0 := by
    by_cases hzero : β=0
    · simp [hzero]
    · rw [(hE (lt_of_le_of_ne hb (Ne.symm hzero))).e0,mul_zero]
  have hE2 : β*growth p E 2=0 := by
    by_cases hzero : β=0
    · simp [hzero]
    · rw [(hE (lt_of_le_of_ne hb (Ne.symm hzero))).e2,mul_zero]
  have h0:=hsat 0; have h2:=hsat 2; have h1:=hsat 1
  simp only [hA.a0,hD.d0,hE0,mul_zero,zero_add,add_zero] at h0
  simp only [hC.c2,hE2,mul_zero,add_zero] at h2
  have hD2 := last_positive p hp D hD
  have hA2 : growth p A 2<0 := by
    have hpositive:=mul_pos hd hD2
    have hnegative : α*growth p A 2<0 := by linarith only [h2,hpositive]
    by_contra hn
    have hnprod:=mul_nonneg (le_of_lt ha) (le_of_not_gt hn)
    linarith only [hnegative,hnprod]
  have hC0 : growth p C 0≤0 := by
    by_contra hn
    have hpositive:=mul_pos hc (lt_of_not_ge hn)
    linarith only [h0,hpositive]
  have hC1 := terminal_positive p hp A C hA hC hA2 hC0
  have hD1 := positive_first_rate p hp A D hA hA2 hD.D1
    (by rw [hD.D2]) hD.D3 hD.D4 hD.d5 (le_of_lt hD2)
  have hE1 : 0≤β*growth p E 1 := by
    by_cases hzero : β=0
    · simp [hzero]
    · have hepos:=lt_of_le_of_ne hb (Ne.symm hzero)
      have he:=hE hepos
      have hrate:=positive_first_rate p hp A E hA hA2 he.E1 he.E2
        (by rw [he.E3]) he.E4 he.e5 (by rw [he.e2])
      exact le_of_lt (mul_pos hepos hrate)
  simp only [hA.a1,mul_zero,zero_add] at h1
  have hcpos:=mul_pos hc hC1
  have hdpos:=mul_pos hd hD1
  linarith only [h1,hcpos,hdpos,hE1]

end Maths.SixSpeciesClassification.ProfileAUVWSource35
