import Maths.SixSpeciesClassification.BulkDistinctScalarGeometry
import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters
namespace HighChart
noncomputable section

def target (a E f g l u z s w : ℝ) : ℝ :=
  let ee := 1+E
  let F := 1+f
  let D := 1+u
  let S := 1+s
  let N := F+l*g+F*w
  let Tn := (a+s)*N+l*F*S
  let Bn := D*(ee*Tn+z*F*S)-u*F*S
  let Pn := D*(ee*Tn+z*F*S)
  let S0n := D*ee*Tn+z*F*S
  let Cn := Pn+f*S0n+g*u*Tn
  let V := 1+l*(ee*f+g)
  let D0n := (a-1)*V*u*N*D*F+Bn*l*f*F-Bn*N*D
  let Lin := F*(1+l*g)+ee*N*D
  let Ljn := f*F+(ee*f+g)*N*D
  (ee*u*N+Bn)*Cn*(Lin+Ljn)-g*E*z*D0n*u*F*S

theorem target_eq_n81 (a E f g l u z s w : ℝ) :
    target a E f g l u z s w=HighSplitCoefficient.n81 a E f g l u z s w := by
  rfl

theorem transport (z : Parameters) (u budget s w : ℝ)
    (hD : (1+u)*z.d0=1) (hsk : s*z.k=z.p)
    (hNk : 1+z.f+z.l*z.g+(1+z.f)*w=(1+z.f)*(1+s)*z.k)
    (hbudget : budget=(1-z.d0)*z.P-z.e*z.T) :
    target z.a0 (z.e-1) z.f z.g z.l u budget s w =
      u^2*(1+z.f+z.l*z.g+(1+z.f)*w)*(1+u)*(1+z.f)^2*(1+s)*z.HR := by
  let F := 1+z.f
  let D := 1+u
  let S := 1+s
  let N := F+z.l*z.g+F*w
  let Tn := (z.a0+s)*N+z.l*F*S
  let Bn := D*(z.e*Tn+budget*F*S)-u*F*S
  let Pn := D*(z.e*Tn+budget*F*S)
  let S0n := D*z.e*Tn+budget*F*S
  let Cn := Pn+z.f*S0n+z.g*u*Tn
  let D0n := (z.a0-1)*z.VD*u*N*D*F+Bn*z.l*z.f*F-Bn*N*D
  let Lin := F*(1+z.l*z.g)+z.e*N*D
  let Ljn := z.f*F+(z.e*z.f+z.g)*N*D
  have hN : N=F*S*z.k := hNk
  have hNF : N=F*z.K := by
    rw [hN]
    dsimp only [S,K]
    linear_combination F*hsk
  have hTn : Tn=F*S*z.T := by
    dsimp only [Tn]
    rw [hN]
    dsimp only [T]
    linear_combination F*S*hsk
  have hDb : D*(z.e*z.T+budget)=u*z.P := by
    rw [hbudget]
    dsimp only [D]
    linear_combination -z.P*hD
  have hBn : Bn=u*N*z.b := by
    calc
      Bn=F*S*(D*(z.e*z.T+budget)-u) := by
        dsimp only [Bn]; rw [hTn]; ring
      _=F*S*(u*z.P-u) := by rw [hDb]
      _=u*N*z.b := by rw [hN]; dsimp only [P]; ring
  have hPn : Pn=u*F*S*z.P := by
    calc
      Pn=F*S*(D*(z.e*z.T+budget)) := by
        dsimp only [Pn]; rw [hTn]; ring
      _=u*F*S*z.P := by rw [hDb]; ring
  have hS0aux : D*z.e*z.T+budget=u*z.S0 := by
    rw [hbudget]
    dsimp only [D,S0]
    linear_combination -z.P*hD
  have hS0n : S0n=u*F*S*z.S0 := by
    calc
      S0n=F*S*(D*z.e*z.T+budget) := by
        dsimp only [S0n]; rw [hTn]; ring
      _=u*F*S*z.S0 := by rw [hS0aux]; ring
  have hCn : Cn=u*F*S*z.C3n := by
    dsimp only [Cn]
    rw [hPn,hS0n,hTn]
    dsimp only [C3n]
    ring
  have hD0n : D0n=u*N*D*F*z.D0oldn := by
    dsimp only [D0n]
    rw [hBn]
    dsimp only [D0oldn]
    change (z.a0-1)*z.VD*u*N*D*F+u*N*z.b*z.l*z.f*F-u*N*z.b*N*D=
      u*N*D*F*((z.a0-1)*z.VD+z.b*z.d0*z.l*z.f-z.b*z.K)
    have hDD : D*z.d0=1 := hD
    linear_combination -(u*N*z.b*z.l*z.f*F)*hDD-(u*N*z.b*D)*hNF
  have hLin : Lin=D*F*z.Li := by
    dsimp only [Lin,Li]
    have hDD : D*z.d0=1 := hD
    linear_combination -(F*(1+z.l*z.g))*hDD+z.e*D*hNF
  have hLjn : Ljn=D*F*z.Lj := by
    dsimp only [Ljn,Lj]
    have hDD : D*z.d0=1 := hD
    linear_combination -(z.f*F)*hDD+(z.e*z.f+z.g)*D*hNF
  have hbud : budget=z.P-z.S0 := by
    rw [hbudget]; dsimp only [S0]; ring
  have hR : z.HR=(z.e+z.b)*z.C3n*(z.Li+z.Lj)-z.g*(z.e-1)*budget*z.D0oldn := by
    rw [hbud]; dsimp only [HR,HV,HW]; ring
  have hee : 1+(z.e-1)=z.e := by ring
  unfold target
  rw [hee]
  change (z.e*u*N+Bn)*Cn*(Lin+Ljn)-z.g*(z.e-1)*budget*D0n*u*F*S=
    u^2*N*D*F^2*S*z.HR
  rw [hBn,hCn,hLin,hLjn,hD0n,hR]
  ring

end
end HighChart
end Maths.SixSpeciesClassification.BulkDistinct
