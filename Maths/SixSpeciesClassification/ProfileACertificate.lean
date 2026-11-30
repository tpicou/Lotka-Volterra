import Maths.SixSpeciesClassification.ProfileARowCollapse

/-! Coefficients and exact affine form of the two repaired anchor functional.
Universal positivity on stationary points is a separate consumer. -/
namespace Maths.SixSpeciesClassification.ProfileACertificate
open ProfileAExclusion ProfileAMatrix ProfileARowCollapse
noncomputable section

def GB (p : Parameters) (b : State) : ℝ := growth p b 5
def GD (p : Parameters) (d : State) : ℝ := growth p d 2
def ID (p : Parameters) (d : State) : ℝ := -growth p d 1
def EB (p : Parameters) (b : State) : ℝ := -growth p b 2
def lam (p : Parameters) (b d : State) : ℝ := GD p d*GB p b
def u (p : Parameters) (b d : State) : ℝ := p.a*p.i*p.j*ID p d*GB p b
def v (p : Parameters) (b d : State) : ℝ := p.a*p.i*p.j*ID p d*EB p b
def tau (p : Parameters) (b d : State) : ℝ := v p b d*p.k/p.j
def rho (p : Parameters) (b d : State) : ℝ :=
  (lam p b d*p.i*(1+p.b*p.j)+tau p b d)/p.i
def scale (p : Parameters) (b d : State) : ℝ :=
  lam p b d*p.a*p.d+u p b d*p.f+v p b d*p.l+rho p b d
def gamma (b d : State) : ℝ := (d 3-b 3)/d 5
def alpha (b d : State) : ℝ := 1-b 3-gamma b d
def functional (p : Parameters) (b d x : State) : ℝ :=
  lam p b d*L p x+u p b d*growth p x 2+v p b d*growth p x 5+
    tau p b d*growth p x 4+rho p b d*growth p x 3

theorem anchor_bounds (p : Parameters) (hp : Positive p) (d : State)
    (hd : FacePhysical p 57 d) : d 3 < 1 ∧ 1 < d 5 := by
  have h0 := hd.resident 0 (by decide)
  have h3 := hd.resident 3 (by decide)
  have h4 := hd.resident 4 (by decide)
  have h5 := hd.resident 5 (by decide)
  have hz1 := hd.absent 1 (by decide)
  have hz2 := hd.absent 2 (by decide)
  simp [growth,hz1,hz2] at h0 h3 h4 h5
  let S := 1+p.b*p.j
  let M := p.k+p.i*p.j*p.l
  let N := S+p.c*M
  obtain ⟨ha,hb,hc,hd',he,hf,hg,hh,hi,hj,hk,hl⟩ := hp
  have hS : 0 < S := by dsimp [S]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have e3 : 1-d 3=p.h-p.i*p.j*(d 0-1) := by
    linear_combination h3+p.i*h4
  have e5 : d 5-1=p.l*p.h-M*(d 0-1) := by
    dsimp [M]
    linear_combination -h5+p.l*e3
  have e0 : N*(d 0-1)=p.c*p.l*p.h-p.a := by
    dsimp [N,S,M] at ⊢ e5
    linear_combination -h0+p.b*h4+p.c*e5
  have e3' : N*(1-d 3)=p.h*S+p.h*p.c*p.k+p.i*p.j*p.a := by
    dsimp [N,S,M] at ⊢ e0
    linear_combination (1+p.b*p.j+p.c*(p.k+p.i*p.j*p.l))*e3-p.i*p.j*e0
  have e5' : N*(d 5-1)=p.l*p.h*S+M*p.a := by
    dsimp [N,S,M] at ⊢ e0 e5
    linear_combination (1+p.b*p.j+p.c*(p.k+p.i*p.j*p.l))*e5-
      (p.k+p.i*p.j*p.l)*e0
  have hp3 : 0 < p.h*S+p.h*p.c*p.k+p.i*p.j*p.a := by positivity
  have hp5 : 0 < p.l*p.h*S+M*p.a := by positivity
  constructor <;> nlinarith

theorem GD_gt_one (p : Parameters) (hp : Positive p) (d : State)
    (hd : FacePhysical p 57 d) : 1 < GD p d := by
  obtain ⟨h3,h5⟩ := anchor_bounds p hp d hd
  have hz2 := hd.absent 2 (by decide)
  simp [GD,growth,hz2]
  nlinarith [mul_pos hp.f (sub_pos.mpr h3),mul_pos hp.g (sub_pos.mpr h5)]

theorem lam_positive (p : Parameters) (hp : Positive p) (b d : State)
    (hb : FacePhysical p 27 b) (hd : FacePhysical p 57 d) : 0 < lam p b d := by
  exact mul_pos (lt_trans zero_lt_one (GD_gt_one p hp d hd))
    (reference_growth5_positive p hp b hb)

theorem u_positive (p : Parameters) (hp : Positive p) (b d : State)
    (hb : FacePhysical p 27 b) (hID : 0 < ID p d) : 0 < u p b d := by
  have ha := hp.a; have hi := hp.i; have hj := hp.j
  have hGB : 0 < GB p b := reference_growth5_positive p hp b hb
  dsimp [u]
  positivity

theorem scale_positive (p : Parameters) (hp : Positive p) (b d : State)
    (hb : FacePhysical p 27 b) (hd : FacePhysical p 57 d)
    (hID : 0 < ID p d) (hEB : 0 < EB p b) : 0 < scale p b d := by
  have hl := lam_positive p hp b d hb hd
  have hu := u_positive p hp b d hb hID
  have ha := hp.a; have hi := hp.i; have hj := hp.j
  have hk := hp.k; have hb' := hp.b; have hd' := hp.d; have hf := hp.f; have hl' := hp.l
  have hv : 0 < v p b d := by dsimp [v]; positivity
  have ht : 0 < tau p b d := by dsimp [tau]; positivity
  have hr : 0 < rho p b d := by dsimp [rho]; positivity
  dsimp [scale]
  positivity

theorem alpha_positive (p : Parameters) (hp : Positive p) (b d : State)
    (hb : FacePhysical p 27 b) (hd : FacePhysical p 57 d)
    (hID : 0 < ID p d) : 0 < alpha b d := by
  have hb1 := hb.positive 1 (by decide)
  have hb2 := hb.absent 2 (by decide)
  have hd1 := hd.absent 1 (by decide)
  have hd2 := hd.absent 2 (by decide)
  have hrb1 := hb.resident 1 (by decide)
  simp [growth,hb2] at hrb1
  have hg1 : growth p d 1 < 0 := by simpa [ID] using hID
  have hdif : growth p d 1=b 1-p.d*(d 0-b 0) := by
    simp [growth,hd1,hd2]
    linear_combination hrb1
  have hT : 0 < d 0-b 0 := by nlinarith [hp.d]
  have hd4 := hd.resident 4 (by decide)
  have hb4 := hb.resident 4 (by decide)
  have hd3 := hd.resident 3 (by decide)
  have hb3 := hb.resident 3 (by decide)
  simp [growth,hd2,hb2] at hd4 hb4 hd3 hb3
  have he3 : d 3-b 3=p.i*p.j*(d 0-b 0) := by
    linear_combination -hd3+hb3-p.i*hd4+p.i*hb4
  have hdb3 : 0 < d 3-b 3 := by rw [he3]; exact mul_pos (mul_pos hp.i hp.j) hT
  obtain ⟨hlt3,hgt5⟩ := anchor_bounds p hp d hd
  have hb3lt : b 3 < 1 := by linarith
  have hz : d 5 ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt5)
  have hgam : gamma b d*d 5=d 3-b 3 := by simp [gamma,hz]
  have hid : alpha b d*d 5=(1-b 3)*(d 5-1)+(1-d 3) := by
    dsimp [alpha]
    linear_combination -hgam
  have hpos : 0 < (1-b 3)*(d 5-1)+(1-d 3) :=
    add_pos (mul_pos (sub_pos.mpr hb3lt) (sub_pos.mpr hgt5)) (sub_pos.mpr hlt3)
  have hprod : 0 < alpha b d*d 5 := by rw [hid]; exact hpos
  exact (mul_pos_iff_of_pos_right (lt_trans zero_lt_one hgt5)).mp hprod

private def coef2 (p : Parameters) (b d : State) : ℝ :=
  lam p b d*(p.i*p.j*p.a*p.e+p.a*p.d*p.h)-u p b d+rho p b d*p.h
private def coef5 (p : Parameters) (b d : State) : ℝ :=
  lam p b d*p.i*p.j*p.c+u p b d*p.g-v p b d

private theorem functional_affine (p : Parameters) (hp : Positive p) (b d x : State)
    (hb2 : b 2=0) (hb5 : b 5=0) :
    functional p b d x=functional p b d b+scale p b d*(b 3-x 3)+
      coef2 p b d*x 2+coef5 p b d*x 5 := by
  have hi := ne_of_gt hp.i
  have hj := ne_of_gt hp.j
  simp [functional,L,K,H,growth,scale,coef2,coef5,rho,tau,Parameters.P,hb2,hb5]
  field_simp
  ring

private theorem at_reference (p : Parameters) (b d : State)
    (hb : FacePhysical p 27 b) : functional p b d b=0 := by
  have h0 := hb.resident 0 (by decide)
  have h1 := hb.resident 1 (by decide)
  have h3 := hb.resident 3 (by decide)
  have h4 := hb.resident 4 (by decide)
  simp only [functional,L,K,H,h0,h1,h3,h4,mul_zero,zero_add,add_zero]
  simp [u,v,EB,GB]
  ring

private theorem at_anchor (p : Parameters) (b d : State)
    (hd : FacePhysical p 57 d) : functional p b d d=0 := by
  have h0 := hd.resident 0 (by decide)
  have h3 := hd.resident 3 (by decide)
  have h4 := hd.resident 4 (by decide)
  have h5 := hd.resident 5 (by decide)
  simp only [functional,L,K,H,h0,h3,h4,h5,mul_zero,zero_add,add_zero]
  simp [lam,u,GD,ID]
  ring

theorem functional_eq (p : Parameters) (hp : Positive p) (b d x : State)
    (hb : FacePhysical p 27 b) (hd : FacePhysical p 57 d) :
    functional p b d x=scale p b d*(b 3-x 3+alpha b d*x 2+gamma b d*x 5) := by
  have hb2 := hb.absent 2 (by decide)
  have hb5 := hb.absent 5 (by decide)
  have hd2 := hd.absent 2 (by decide)
  have hd5 := hd.positive 5 (by decide)
  have hdb := functional_affine p hp b d d hb2 hb5
  rw [at_anchor p b d hd,at_reference p b d hb,hd2] at hdb
  have hone : functional p b d (fun _ => 1)=0 := by
    simp [functional,L,K,H,growth]
  have hfull := functional_affine p hp b d (fun _ => 1) hb2 hb5
  rw [hone,at_reference p b d hb] at hfull
  have hc5 : coef5 p b d=scale p b d*gamma b d := by
    rw [gamma,← mul_div_assoc]
    apply (eq_div_iff (ne_of_gt hd5)).2
    nlinarith only [hdb]
  have hc2 : coef2 p b d=scale p b d*alpha b d := by
    dsimp [alpha]
    rw [hc5] at hfull
    nlinarith only [hfull]
  rw [functional_affine p hp b d x hb2 hb5,at_reference p b d hb,hc2,hc5]
  ring

end
end Maths.SixSpeciesClassification.ProfileACertificate
