import Maths.SixSpeciesClassification.BulkDistinctDefinitions

namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

namespace Parameters
def HU (z : Parameters) := (z.e+z.b)*z.C3n*z.VD+z.g*(z.e-1)*z.D0oldn*z.P
def HV (z : Parameters) := (z.e+z.b)*z.C3n*z.Li+z.g*(z.e-1)*z.D0oldn*z.S0
def HW (z : Parameters) := (z.e+z.b)*z.C3n*z.Lj-z.g*(z.e-1)*z.D0oldn*z.P
def HR (z : Parameters) := z.HV+z.HW
end Parameters

theorem T_pos {z : Parameters} (hz : Positives z) : 0<z.T := by
  have := a0_pos hz; have := hz.k; have := hz.l; have := hz.p
  dsimp [T]; positivity

theorem S0_pos {z : Parameters} (hz : Positives z) : 0<z.S0 := by
  have := d0_pos hz; have := P_pos hz; have := hz.e; have := T_pos hz
  dsimp [S0]; positivity

theorem C3n_pos {z : Parameters} (hz : Positives z) : 0<z.C3n := by
  have := P_pos hz; have := S0_pos hz; have := T_pos hz
  have := hz.f; have := hz.g
  dsimp [C3n]; positivity

theorem HU_pos {z : Parameters} (hz : Positives z) (he : 1<z.e)
    (hD : 0<z.D0oldn) : 0<z.HU := by
  have := hz.e; have := hz.b; have := hz.g
  have := C3n_pos hz; have := VD_pos hz; have := P_pos hz
  have : 0<z.e-1 := sub_pos.mpr he
  dsimp [HU]; positivity

theorem HV_pos {z : Parameters} (hz : Positives z) (he : 1<z.e)
    (hD : 0<z.D0oldn) : 0<z.HV := by
  have := hz.e; have := hz.b; have := hz.g; have := hz.l; have := hz.k; have := hz.p
  have := C3n_pos hz; have := d0_pos hz; have := S0_pos hz
  have : 0<z.e-1 := sub_pos.mpr he
  dsimp [HV,Li,K]; positivity

theorem H50formal_decomposition (z : Parameters) :
    z.H50formal=z.HU*(1+z.h)+z.HV*z.q+z.HR*z.j := by
  dsimp [H50formal,HU,HV,HR,HW,D4n,C4n,q]
  ring

theorem H50formal_of_high {z : Parameters} (hz : Positives z) (he : 1<z.e)
    (hq : 0<z.q) (hD : 0<z.D0oldn) (hR : 0<z.HR) : 0<z.H50formal := by
  rw [H50formal_decomposition]
  have := HU_pos hz he hD; have := HV_pos hz he hD
  have := hz.h; have := hz.j
  positivity

theorem v0_pos {z : Parameters} (hz : Positives z) (he : 1<z.e)
    (hD2 : 0<z.D2n) : 0<z.v0 := by
  have hd := d0_pos hz
  have he1 : 0<z.e-1 := sub_pos.mpr he
  have hl := hz.l; have hf := hz.f; have hg := hz.g; have he0 := hz.e
  have hp : 0<z.D2n+(z.e-1+z.d0)*(1+z.l*z.g)+z.e*z.l*z.f*(z.e-1) := by positivity
  have hid : z.e*z.v0=z.D2n+(z.e-1+z.d0)*(1+z.l*z.g)+z.e*z.l*z.f*(z.e-1) := by
    dsimp [v0,D2n]; ring
  rw [←hid] at hp
  exact (mul_pos_iff_of_pos_left hz.e).mp hp

theorem Zcone_pos {z : Parameters} (hz : Positives z) (he : 1<z.e)
    (hD2 : 0<z.D2n) (hcone : 0< -z.v0+z.d0*z.Zcone) : 0<z.Zcone := by
  have hv := v0_pos hz he hD2
  have hm : 0<z.d0*z.Zcone := by linarith
  exact (mul_pos_iff_of_pos_left (d0_pos hz)).mp hm

theorem low_cone_budget {z : Parameters} (hz : Positives z) (he : 1<z.e)
    (hq : 0<z.q) (hD2 : 0<z.D2n) (hC4 : 0<z.C4n)
    (hcone : 0< -z.v0+z.d0*z.Zcone)
    (tau : ℝ) (htau : 0<tau) (hwt : z.omega= -z.l*z.f*tau) :
    tau*z.j<z.h ∧ 0<(1-z.d0-tau)*z.P-z.e*z.T := by
  have hZ := Zcone_pos hz he hD2 hcone
  have hl := hz.l; have hf := hz.f; have hg := hz.g
  have hzeta : z.zeta<0 := by
    have hid : (1+z.f)*z.zeta=z.omega-z.l*z.g*z.f := by
      dsimp [zeta,omega]; ring
    have hsum : 0<z.l*z.f*tau+z.l*z.g*z.f := by positivity
    have hm : (1+z.f)*z.zeta<0 := by rw [hid,hwt]; nlinarith only [hsum]
    by_contra hn
    have hbad := mul_nonneg (show 0≤1+z.f by positivity) (le_of_not_gt hn)
    linarith only [hm,hbad]
  have hzq : z.zeta*z.q<0 := mul_neg_of_neg_of_pos hzeta hq
  have hid : z.l*z.f*(z.h-tau*z.j)=z.Zcone-z.zeta*z.q := by
    dsimp [Zcone]; rw [hwt]; ring
  have hh0 : 0<z.l*z.f*(z.h-tau*z.j) := by rw [hid]; linarith
  have hh : tau*z.j<z.h := sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos hl hf)).mp hh0)
  have hP := P_pos hz
  have hS := S0_pos hz
  have hrest : 0<z.P*(1+z.h-tau*z.j)+z.q*z.S0 := by
    have : 0<1+z.h-tau*z.j := by linarith
    positivity
  have hdecomp : z.j*((1-z.d0-tau)*z.P-z.e*z.T)=
      z.C4n+z.P*(1+z.h-tau*z.j)+z.q*z.S0 := by
    dsimp [C4n,q,S0]; ring
  have hproduct : 0<z.j*((1-z.d0-tau)*z.P-z.e*z.T) := by
    rw [hdecomp]; linarith
  exact ⟨hh,(mul_pos_iff_of_pos_left hz.j).mp hproduct⟩

theorem H50formal_of_low {z : Parameters} (hz : Positives z) (he : 1<z.e)
    (hq : 0<z.q) (hD : 0<z.D0oldn) (tau : ℝ)
    (hh : tau*z.j<z.h) (hR : 0<z.HR+z.HU*tau) : 0<z.H50formal := by
  have hU := HU_pos hz he hD
  have hV := HV_pos hz he hD
  have hj := hz.j
  have hh0 : 0<z.h-tau*z.j := sub_pos.mpr hh
  have hpos : 0<z.HU+z.HV*z.q+z.HU*(z.h-tau*z.j)+(z.HR+z.HU*tau)*z.j := by positivity
  have hid : z.H50formal=z.HU+z.HV*z.q+z.HU*(z.h-tau*z.j)+(z.HR+z.HU*tau)*z.j := by
    rw [H50formal_decomposition]; ring
  rwa [hid]

end Maths.SixSpeciesClassification.BulkDistinct
