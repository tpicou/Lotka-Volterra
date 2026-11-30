import Maths.SixSpeciesClassification.BulkDistinctLowLtTransport

namespace Maths.SixSpeciesClassification.BulkDistinct
noncomputable section
open Parameters
namespace LowLtChart

theorem inverse_transport (a : Parameters) (ha : Positives a) (tau : ℝ)
    (hwt : a.omega= -a.l*a.f*tau)
    (hbudget : 0<(1-a.d0-tau)*a.P-a.e*a.T) :
    let delta := 1-a.d0-tau
    let x := a.d0/delta
    let y := tau/delta
    let budget := delta*a.P-a.e*a.T
    let s := a.p/a.k
    let v := a.f*tau/a.g-1
    let w := 1/a.K-1
    target a.a0 (a.e-1) a.f x y budget s v w=
      (1+x+y)^2*(1+v)^2*(a.f*y*v)^2*v*(1+w)^2*(1+s)*(a.HR+a.HU*tau) := by
  dsimp only
  generalize hdDef : 1-a.d0-tau=delta at *
  generalize hxDef : a.d0/delta=x at *
  generalize hyDef : tau/delta=y at *
  generalize hbDef : delta*a.P-a.e*a.T=budget at *
  generalize hsDef : a.p/a.k=s at *
  generalize hvDef : a.f*tau/a.g-1=v at *
  generalize hwDef : 1/a.K-1=w at *
  have hdelta : 0<delta := by
    have hprod : 0<delta*a.P := by
      nlinarith only [hbudget,hbDef,mul_pos ha.e (T_pos ha)]
    exact (mul_pos_iff_of_pos_right (P_pos ha)).mp hprod
  have hKpos : 0<a.K := by dsimp [K]; exact add_pos_of_pos_of_nonneg ha.k ha.p
  have hDd : (1+x+y)*delta=1 := by
    rw [← hxDef,← hyDef]
    field_simp [hdelta.ne']
    rw [← hdDef]
    ring
  have hx : a.d0*(1+x+y)=x := by
    apply (mul_right_cancel₀ hdelta.ne')
    have hxd := (div_eq_iff hdelta.ne').mp hxDef
    linear_combination a.d0*hDd+hxd
  have hy : tau*(1+x+y)=y := by
    apply (mul_right_cancel₀ hdelta.ne')
    have hyd := (div_eq_iff hdelta.ne').mp hyDef
    linear_combination tau*hDd+hyd
  have hPd : (1+x+y)*(a.e*a.T+budget)=a.P := by
    rw [← hbDef]
    linear_combination a.P*hDd
  have hK : (1+w)*a.K=1 := by
    rw [← hwDef]
    field_simp [hKpos.ne']
    <;> ring
  have hSk : (1+s)*a.k=a.K := by
    rw [← hsDef]
    dsimp only [K]
    field_simp [ha.k.ne']
    <;> ring
  have hk : (1+w)*(1+s)*a.k=1 := by
    linear_combination (1+w)*hSk+hK
  have hsk : s*a.k=a.p := by
    rw [← hsDef]
    field_simp [ha.k.ne']
  have hp : (1+w)*(1+s)*a.p=s := by
    linear_combination -(1+w)*(1+s)*hsk+s*hk
  have hvg : (1+v)*a.g=a.f*tau := by
    rw [← hvDef]
    field_simp [ha.g.ne']
    <;> ring
  have hgy : (1+x+y)*(1+v)*a.g=a.f*y := by
    linear_combination (1+x+y)*hvg+a.f*hy
  have hL : a.l*a.g*v=(1+a.f)*(1-a.K) := by
    dsimp only [omega] at hwt
    linear_combination a.l*hvg+hwt
  have hLg : a.l*a.g*v*(1+w)=(1+a.f)*w := by
    linear_combination (1+w)*hL-(1+a.f)*hK
  have hb : budget=(1-a.d0-tau)*a.P-a.e*a.T := by
    rw [hdDef]
    exact hbDef.symm
  exact transport a tau x y budget s v w hx hy hPd hK hk hp hgy hLg hb

end LowLtChart
end
end Maths.SixSpeciesClassification.BulkDistinct
