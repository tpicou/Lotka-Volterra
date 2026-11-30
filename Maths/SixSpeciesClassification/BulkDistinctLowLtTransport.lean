import Maths.SixSpeciesClassification.BulkDistinctScalarGeometry
import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct
noncomputable section
open Parameters
namespace LowLtChart

def target (a E f x y z s v w : ℝ) : ℝ :=
  let e := 1+E
  let F := 1+f
  let D := 1+x+y
  let S := 1+s
  let W := 1+w
  let V := 1+v
  let J := f*y*v
  let Tn := (a+s)*J+F*w*V*D*S
  let Bn := D*(e*Tn+z*J*W*S)-J*W*S
  let Pn := D*(e*Tn+z*J*W*S)
  let S0n := (1+x)*e*Tn+x*z*J*W*S
  let Cn := D*V*(Pn+f*S0n)+f*y*Tn
  let Vn := y*v*W+F*w*(e*V*D+y)
  let D0n := (a-1)*Vn*J+Bn*x*F*w*V-Bn*y*v
  let Ln := x*V*F*(v*W+w)+e*D*V*v*F+f*y*v+V*Vn
  (e*J+Bn)*Cn*Ln-f*f*y*D*V*v*W*S*E*z*D0n

theorem target_eq_n97 (a E f x y z s v w : ℝ) :
    target a E f x y z s v w=LowLtSplitCoefficient.n97 a E f x y z s v w := by
  rfl

theorem actual_gap_identity (a : Parameters) (tau budget : ℝ)
    (hb : budget=(1-a.d0-tau)*a.P-a.e*a.T) :
    a.HR+a.HU*tau=(a.e+a.b)*a.C3n*(a.Li+a.Lj+tau*a.VD)-
      a.g*(a.e-1)*budget*a.D0oldn := by
  rw [hb]
  dsimp only [HR,HU,HV,HW,S0]
  ring

theorem transport (a : Parameters) (tau x y budget s v w : ℝ)
    (hx : a.d0*(1+x+y)=x) (hy : tau*(1+x+y)=y)
    (hPd : (1+x+y)*(a.e*a.T+budget)=a.P)
    (hK : (1+w)*a.K=1) (hk : (1+w)*(1+s)*a.k=1)
    (hp : (1+w)*(1+s)*a.p=s)
    (hgy : (1+x+y)*(1+v)*a.g=a.f*y)
    (hLg : a.l*a.g*v*(1+w)=(1+a.f)*w)
    (hb : budget=(1-a.d0-tau)*a.P-a.e*a.T) :
    target a.a0 (a.e-1) a.f x y budget s v w =
      (1+x+y)^2*(1+v)^2*(a.f*y*v)^2*v*(1+w)^2*(1+s)*(a.HR+a.HU*tau) := by
  generalize hDDef : 1+x+y=D at *
  generalize hFDef : 1+a.f=F at *
  generalize hSDef : 1+s=S at *
  generalize hWDef : 1+w=W at *
  generalize hVDef : 1+v=V at *
  generalize hJDef : a.f*y*v=J at *
  generalize hTnDef : (a.a0+s)*J+F*w*V*D*S=Tn
  generalize hPnDef : D*(a.e*Tn+budget*J*W*S)=Pn
  generalize hBnDef : Pn-J*W*S=Bn
  generalize hS0nDef : (1+x)*a.e*Tn+x*budget*J*W*S=S0n
  generalize hCnDef : D*V*(Pn+a.f*S0n)+a.f*y*Tn=Cn
  generalize hVnDef : y*v*W+F*w*(a.e*V*D+y)=Vn
  generalize hD0nDef : (a.a0-1)*Vn*J+Bn*x*F*w*V-Bn*y*v=D0n
  generalize hLnDef : x*V*F*(v*W+w)+a.e*D*V*v*F+a.f*y*v+V*Vn=Ln
  have hL : J*W*a.l=F*w*V*D := by
    rw [← hJDef]
    linear_combination -(v*W*a.l)*hgy+(D*V)*hLg
  have hTn : Tn=J*W*S*a.T := by
    rw [← hTnDef]
    dsimp only [T]
    linear_combination -(a.a0*J)*hk-J*hp-S*hL
  have hPn : Pn=J*W*S*a.P := by
    rw [← hPnDef,hTn]
    linear_combination J*W*S*hPd
  have hBn : Bn=J*a.b := by
    rw [← hBnDef,hPn]
    dsimp only [P]
    linear_combination J*a.b*hk
  have hS0n : S0n=J*W*S*a.S0 := by
    rw [← hS0nDef,hTn,← hx]
    dsimp only [S0]
    linear_combination J*W*S*a.d0*hPd
  have hCn : Cn=D*V*J*W*S*a.C3n := by
    rw [← hCnDef,hPn,hS0n,hTn]
    dsimp only [C3n]
    linear_combination -(J*W*S*a.T)*hgy
  have hVn : Vn=y*v*W*a.VD := by
    rw [← hVnDef]
    dsimp only [VD]
    have hL' : a.f*y*v*W*a.l=F*w*V*D := by rw [hJDef]; exact hL
    linear_combination -a.e*hL'-y*hLg
  have hXL : x*F*w*V=a.d0*J*W*a.l := by
    linear_combination -(F*w*V)*hx-a.d0*hL
  have hD0n : D0n=J*y*v*W*a.D0oldn := by
    rw [← hD0nDef,hVn,hBn]
    dsimp only [D0oldn]
    have hXL' : x*F*w*V=a.d0*a.f*y*v*W*a.l := by
      linear_combination hXL-a.d0*W*a.l*hJDef
    linear_combination (J*a.b)*hXL'+(J*a.b*y*v)*hK
  have hLA : x*V*F*(v*W+w)=D*V*v*W*a.d0*(F+a.l*a.g) := by
    linear_combination -(V*F*(v*W+w))*hx-(a.d0*D*V)*hLg
  have hLB : a.e*D*V*v*F=D*V*v*W*a.K*a.e*F := by
    linear_combination -(a.e*D*V*v*F)*hK
  have hLC : a.f*y*v=D*V*v*W*a.K*a.g := by
    linear_combination -v*hgy-(D*V*a.g*v)*hK
  have hLD : V*Vn=D*V*v*W*tau*a.VD := by
    rw [hVn]
    linear_combination -(V*v*W*a.VD)*hy
  have hLn : Ln=D*V*v*W*(a.Li+a.Lj+tau*a.VD) := by
    rw [← hLnDef,hLA,hLB,hLC,hLD,← hFDef]
    dsimp only [Li,Lj]
    ring
  have hid : target a.a0 (a.e-1) a.f x y budget s v w=
      (a.e*J+Bn)*Cn*Ln-a.f*a.f*y*D*V*v*W*S*(a.e-1)*budget*D0n := by
    dsimp only [target]
    have he : 1+(a.e-1)=a.e := by ring
    have hLnDef' := hLnDef
    rw [hJDef] at hLnDef'
    rw [he,hFDef,hDDef,hSDef,hWDef,hVDef,hJDef,hTnDef,hPnDef,hBnDef,
      hS0nDef,hCnDef,hVnDef,hD0nDef,hLnDef']
  rw [hid,hBn,hCn,hLn,hD0n,actual_gap_identity a tau budget hb]
  linear_combination
    (D*V*J^2*v*W^2*S*(a.e-1)*budget*a.D0oldn)*hgy-
    (D*V*J*v*W^2*S*(a.e-1)*budget*a.D0oldn*a.f*y)*hJDef

end LowLtChart
end
end Maths.SixSpeciesClassification.BulkDistinct
