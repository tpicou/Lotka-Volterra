import Maths.SixSpeciesClassification.BulkDistinctScalarGeometry

namespace Maths.SixSpeciesClassification.BulkDistinct
noncomputable section
open Parameters
namespace LowGeChart

def target (a E f l x y z s v : ℝ) : ℝ :=
  let e := 1+E
  let F := 1+f
  let D := 1+x+y
  let S := 1+s
  let N := F+l*v
  let Gn := f*y+v*D
  let Tn := (a+s)*N+l*F*S
  let Bn := D*(e*Tn+z*F*S)-F*S
  let Pn := D*(e*Tn+z*F*S)
  let S0n := (1+x)*e*Tn+x*z*F*S
  let Cn := D*(Pn+f*S0n)+Gn*Tn
  let Vn := D*(1+l*e*f)+l*Gn
  let D0n := (a-1)*Vn*N*F+Bn*x*l*f*F-Bn*N*D
  let Ln := x*F*(F*D+l*Gn)+N*D*(e*F*D+Gn)+y*Vn*F
  (e*N+Bn)*Cn*Ln-Gn*E*z*D0n*D*F*S

theorem actual_gap_identity (a : Parameters) (tau : ℝ) :
    a.HR+a.HU*tau=(a.e+a.b)*a.C3n*(a.Li+a.Lj+tau*a.VD)-
      a.g*(a.e-1)*((1-a.d0-tau)*a.P-a.e*a.T)*a.D0oldn := by
  dsimp [HR,HU,HV,HW,S0]
  ring

theorem transport (a : Parameters) (ha : Positives a) (tau : ℝ)
    (_htau : 0<tau) (hwt : a.omega= -a.l*a.f*tau)
    (hbudget : 0<(1-a.d0-tau)*a.P-a.e*a.T) :
    let delta := 1-a.d0-tau
    let x := a.d0/delta
    let y := tau/delta
    let z := delta*a.P-a.e*a.T
    let s := a.p/a.k
    let v := a.g-a.f*tau
    target a.a0 (a.e-1) a.f a.l x y z s v=
      (1+x+y)^3*((1+a.f)+a.l*v)*(1+a.f)^2*(1+s)*(a.HR+a.HU*tau) := by
  dsimp only
  generalize hdeltaDef : 1-a.d0-tau=delta at *
  generalize hxDef : a.d0/delta=x at *
  generalize hyDef : tau/delta=y at *
  generalize hzDef : delta*a.P-a.e*a.T=z at *
  generalize hsDef : a.p/a.k=s at *
  generalize hvDef : a.g-a.f*tau=v at *
  generalize hDDef : 1+x+y=D at *
  generalize hFDef : 1+a.f=F at *
  generalize hSDef : 1+s=S at *
  generalize hNDef : F+a.l*v=N at *
  generalize hGnDef : a.f*y+v*D=Gn
  generalize hTnDef : (a.a0+s)*N+a.l*F*S=Tn
  generalize hPnDef : D*(a.e*Tn+z*F*S)=Pn
  generalize hBnDef : Pn-F*S=Bn
  generalize hS0nDef : (1+x)*a.e*Tn+x*z*F*S=S0n
  generalize hCnDef : D*(Pn+a.f*S0n)+Gn*Tn=Cn
  generalize hVnDef : D*(1+a.l*a.e*a.f)+a.l*Gn=Vn
  generalize hD0nDef : (a.a0-1)*Vn*N*F+Bn*x*a.l*a.f*F-Bn*N*D=D0n
  generalize hLnDef : x*F*(F*D+a.l*Gn)+N*D*(a.e*F*D+Gn)+y*Vn*F=Ln
  have hdelta : 0<delta := by
    have hT := T_pos ha
    have hprod : 0<delta*a.P := by nlinarith only [hbudget,hzDef,mul_pos ha.e hT]
    exact (mul_pos_iff_of_pos_right (P_pos ha)).mp hprod
  have hDd : D*delta=1 := by
    rw [← hDDef,← hxDef,← hyDef]
    field_simp [hdelta.ne']
    rw [← hdeltaDef]
    ring
  have hx : x=a.d0*D := by
    rw [← hxDef]
    apply (div_eq_iff hdelta.ne').2
    linear_combination -(a.d0)*hDd
  have hy : y=tau*D := by
    rw [← hyDef]
    apply (div_eq_iff hdelta.ne').2
    linear_combination -tau*hDd
  have hN : N=F*a.K := by
    dsimp [omega] at hwt
    rw [← hNDef,← hFDef,← hvDef]
    nlinarith only [hwt]
  have hGn : Gn=D*a.g := by rw [← hGnDef,hy,← hvDef]; ring
  have hSk : S*a.k=a.K := by
    rw [← hSDef,← hsDef]
    dsimp [K]
    field_simp [ha.k.ne']
  have hTn : Tn=F*S*a.T := by
    rw [← hTnDef]
    rw [hN,← hSk]
    rw [← hSDef,← hsDef]
    dsimp [T]
    field_simp [ha.k.ne']
    ring
  have hPd : D*(a.e*a.T+z)=a.P := by
    rw [← hzDef]
    linear_combination a.P*hDd
  have hPn : Pn=F*S*a.P := by
    rw [← hPnDef]
    rw [hTn]
    linear_combination F*S*hPd
  have hBn : Bn=N*a.b := by
    rw [← hBnDef]
    rw [hPn,hN,← hSk]
    dsimp [P]
    ring
  have hS0n : S0n=F*S*a.S0 := by
    rw [← hS0nDef]
    rw [hTn,hx]
    dsimp [S0]
    linear_combination F*S*a.d0*hPd
  have hCn : Cn=D*F*S*a.C3n := by
    rw [← hCnDef]
    rw [hPn,hS0n,hGn,hTn]
    dsimp [C3n]
    ring
  have hVn : Vn=D*a.VD := by
    rw [← hVnDef]
    rw [hGn]
    dsimp [VD]
    ring
  have hD0n : D0n=D*N*F*a.D0oldn := by
    rw [← hD0nDef]
    rw [hVn,hBn,hx]
    dsimp [D0oldn]
    linear_combination -(D*N*a.b)*hN
  have hLn : Ln=D^2*F*(a.Li+a.Lj+tau*a.VD) := by
    rw [← hLnDef]
    rw [hx,hy,hGn,hVn,hN]
    rw [← hFDef]
    dsimp [Li,Lj]
    ring
  have hid : target a.a0 (a.e-1) a.f a.l x y z s v=
      (a.e*N+Bn)*Cn*Ln-Gn*(a.e-1)*z*D0n*D*F*S := by
    dsimp [target]
    have he : 1+(a.e-1)=a.e := by ring
    rw [he]
    rw [hFDef,hDDef,hSDef,hNDef,hGnDef,hTnDef,hPnDef,hBnDef,hS0nDef,hCnDef,hVnDef,hD0nDef,hLnDef]
  change target a.a0 (a.e-1) a.f a.l x y z s v=D^3*N*F^2*S*(a.HR+a.HU*tau)
  rw [hid,hBn,hCn,hLn,hGn,hD0n,actual_gap_identity]
  rw [← hzDef,← hdeltaDef]
  ring

end LowGeChart
end
end Maths.SixSpeciesClassification.BulkDistinct
