import Maths.SixSpeciesClassification.BulkAveraged4e

namespace Maths.SixSpeciesClassification.BulkAveraged4e
noncomputable section
open Parameters

theorem face43_coordinates (p : Parameters) (hp : Positive p) (x : State)
    (hx : FacePhysical p 43 x) :
    x 5=1-p.R ∧ x 1=1-p.r-p.z ∧ x 3=1-p.g-p.f*(p.r+p.z) := by
  have h0 := hx.resident 0 (by decide)
  have h1 := hx.resident 1 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz4 := hx.absent 4 (by decide)
  have h05 := normalized_row05 p hp x
  rw [h0,h5,hz2,hz4] at h05
  simp only [mul_zero,zero_div,zero_add,zero_sub,mul_neg_one] at h05
  have hx5 : x 5=1-p.R := by dsimp [R]; nlinarith only [h05]
  have hx1 : x 1=1-p.r-p.z := by
    simp [growth,hz2,hx5,R] at h1
    dsimp [r,z]
    nlinarith only [h1]
  have hx3 : x 3=1-p.g-p.f*(p.r+p.z) := by
    simp [growth,hz2,hx1] at h3
    nlinarith only [h3]
  exact ⟨hx5,hx1,hx3⟩

theorem face43_growth4 (p : Parameters) (hp : Positive p) (x : State)
    (hx : FacePhysical p 43 x) : growth p x 4=1+p.C+p.J*p.R := by
  obtain ⟨h5,h1,h3⟩ := face43_coordinates p hp x hx
  have h4 := hx.absent 4 (by decide)
  simp [growth,h4,h5,h1,h3,C,J,N,T,R,r,z,alpha]
  field_simp [hp.c.ne']
  ring

theorem face43_bounds (p : Parameters) (hp : Positive p) (x : State)
    (hx : FacePhysical p 43 x) :
    p.r+p.z<1 ∧ p.g+p.f*(p.r+p.z)<1 ∧ p.v<1 ∧ p.g<1 ∧ p.c*p.q<1 := by
  obtain ⟨_,h1,h3⟩ := face43_coordinates p hp x hx
  have hp1 := hx.positive 1 (by decide)
  have hp3 := hx.positive 3 (by decide)
  obtain ⟨_,hq,hzeta,_,hr,hz,_,_,_,_,_⟩ := parameter_signs p hp
  have hsum : p.r+p.z<1 := by linarith only [h1,hp1]
  have hgsum : p.g+p.f*(p.r+p.z)<1 := by linarith only [h3,hp3]
  have hv : p.v<1 := by dsimp [r] at hsum; nlinarith only [hsum,hz,mul_pos hp.c hq]
  have hg : p.g<1 := by nlinarith only [hgsum,mul_pos hp.f (add_pos hr hz)]
  have hcq : p.c*p.q<1 := by dsimp [r] at hsum; linarith only [hsum,hz,hp.v]
  exact ⟨hsum,hgsum,hv,hg,hcq⟩

theorem face58_coordinates (p : Parameters) (hp : Positive p) (x : State)
    (hx : FacePhysical p 58 x) :
    x 1=1-p.v+p.c*(x 5-1) ∧
    x 3=1-p.g-p.f*p.v+p.c*p.f*(x 5-1) ∧
    x 4-1=p.C-p.J*(x 5-1) ∧
    (1+p.l*p.J)*(x 5-1)=p.l*p.C-p.k-p.t := by
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have h1 := hx.resident 1 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.resident 4 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hx1 : x 1=1-p.v+p.c*(x 5-1) := by
    simp [growth,hz2] at h1
    linarith only [h1]
  have hx3 : x 3=1-p.g-p.f*p.v+p.c*p.f*(x 5-1) := by
    simp [growth,hz2,hx1] at h3
    nlinarith only [h3]
  have hx4 : x 4-1=p.C-p.J*(x 5-1) := by
    simp [growth,hx1,hx3] at h4
    dsimp [C,J,N,T,alpha]
    field_simp [hp.c.ne']
    linear_combination -h4
  have hx5 : (1+p.l*p.J)*(x 5-1)=p.l*p.C-p.k-p.t := by
    simp [growth,hz0,hz2] at h5
    linear_combination -h5+p.l*hx4
  exact ⟨hx1,hx3,hx4,hx5⟩

theorem face58_rates (p : Parameters) (hp : Positive p) (x : State)
    (hx : FacePhysical p 58 x) :
    growth p x 2=1+p.d*(p.g+p.f*p.v)-p.d*p.c*p.f*(x 5-1)+p.e*(x 4-1) ∧
    -(p.k/p.D)*growth p x 0=p.q+(x 5-1)-p.zeta*(x 4-1) := by
  obtain ⟨_,h3,_,_⟩ := face58_coordinates p hp x hx
  have hz2 := hx.absent 2 (by decide)
  have h5 := hx.resident 5 (by decide)
  constructor
  · simp [growth,hz2,h3]
    ring
  · have h05 := normalized_row05 p hp x
    rw [hz2,h5] at h05
    simp only [zero_div,add_zero,zero_sub,mul_neg_one] at h05
    nlinarith only [h05]

namespace ReducedMixture
def GA {p : Parameters} (v : ReducedMixture p) : ℝ := growth p v.source 1
def UA {p : Parameters} (v : ReducedMixture p) : ℝ := -growth p v.source 4
def B0 {p : Parameters} (v : ReducedMixture p) : ℝ := growth p v.fixed43 4
def E {p : Parameters} (v : ReducedMixture p) : ℝ := -growth p v.fixed43 2
def K {p : Parameters} (v : ReducedMixture p) : ℝ := growth p v.fixed58 2
def I {p : Parameters} (v : ReducedMixture p) : ℝ := -(p.k/p.D)*growth p v.fixed58 0
def L {p : Parameters} (v : ReducedMixture p) : ℝ := (p.k/p.D)*growth p v.terminal 0
def M {p : Parameters} (v : ReducedMixture p) : ℝ := -growth p v.terminal 1
def X {p : Parameters} (v : ReducedMixture p) : ℝ := v.terminal 2-1
def V {p : Parameters} (v : ReducedMixture p) : ℝ := v.terminal 4-1
def y {p : Parameters} (v : ReducedMixture p) : ℝ := v.terminal 3-1
def w {p : Parameters} (v : ReducedMixture p) : ℝ := 1-v.terminal 5

theorem source_row3 {p : Parameters} (v : ReducedMixture p) : growth p v.source 3≤0 := by
  have h := v.saturated 3
  rw [v.physical43.resident 3 (by decide),v.physical58.resident 3 (by decide),
    v.physicalTerminal.resident3] at h
  simp only [mul_zero,add_zero] at h
  by_contra hn
  have hp := mul_pos v.ham (lt_of_not_ge hn)
  linarith only [h,hp]

theorem terminal_row5 {p : Parameters} (v : ReducedMixture p) : growth p v.terminal 5≤0 := by
  have h := v.saturated 5
  rw [v.source5,v.physical43.resident 5 (by decide),v.physical58.resident 5 (by decide)] at h
  simp only [mul_zero,zero_add] at h
  by_contra hn
  have hp := mul_pos v.hcm (lt_of_not_ge hn)
  linarith only [h,hp]

theorem rate_rows {p : Parameters} (hp : Positive p) (v : ReducedMixture p) :
    v.bm*v.B0≤v.am*v.UA ∧ v.dm*v.K≤v.bm*v.E ∧
    v.cm*v.L≤v.dm*v.I ∧ v.am*v.GA≤v.cm*v.M := by
  have h4 := v.saturated 4
  have h2 := v.saturated 2
  have h0 := v.saturated 0
  have h1 := v.saturated 1
  rw [v.physical58.resident 4 (by decide),v.physicalTerminal.resident4] at h4
  rw [v.source2,v.physicalTerminal.resident2] at h2
  rw [v.source0,v.physical43.resident 0 (by decide)] at h0
  rw [v.physical43.resident 1 (by decide),v.physical58.resident 1 (by decide)] at h1
  have hs : 0<p.k/p.D := div_pos hp.k (parameter_signs p hp).1
  have h0s := mul_nonpos_of_nonneg_of_nonpos hs.le h0
  dsimp [B0,UA,K,E,L,I,GA,M]
  exact ⟨by nlinarith only [h4],by nlinarith only [h2],
    by nlinarith only [h0s],by nlinarith only [h1]⟩

theorem source_loss_positive {p : Parameters} (hp : Positive p) (v : ReducedMixture p) : 0<v.UA := by
  have hb : 0<v.B0 := by
    dsimp [B0]
    rw [face43_growth4 p hp v.fixed43 v.physical43]
    obtain ⟨_,_,_,_,_,_,_,_,hJ,hC,hR⟩ := parameter_signs p hp
    positivity
  have hrow := (rate_rows hp v).1
  have hprod : 0<v.am*v.UA := lt_of_lt_of_le (mul_pos v.hbm hb) hrow
  exact (mul_pos_iff_of_pos_left v.ham).mp hprod

theorem terminal_loss_positive {p : Parameters} (hp : Positive p) (v : ReducedMixture p)
    (hGA : 0<v.GA) : 0<v.M := by
  have hrow := (rate_rows hp v).2.2.2
  have hprod : 0<v.cm*v.M := lt_of_lt_of_le (mul_pos v.ham hGA) hrow
  exact (mul_pos_iff_of_pos_left v.hcm).mp hprod

end ReducedMixture
end
end Maths.SixSpeciesClassification.BulkAveraged4e
