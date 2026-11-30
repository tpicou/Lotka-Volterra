import Maths.SixSpeciesClassification.B01PhiChart1
import Maths.SixSpeciesClassification.B01PhiChart2
import Maths.SixSpeciesClassification.B01PooledFacts
import Maths.SixSpeciesClassification.BulkDistinctScalarGeometry

/-! The inequality `Phi > 0` on the low chart, from the generated certificates.

`Phi = (HU+HW)*(-omega) + HR*f*(K-1+l)` is the only new real-algebra input of Lemma Y
(`H50formal ≥ 0` under `h+q > 0`). Chart 1 covers `K ≥ 1` (with `omega < 0`), chart 2
covers `K < 1` with `K-1+l > 0`. In both charts the cleared target has only nonnegative
coefficients; the generated modules prove its positivity. -/
namespace Maths.SixSpeciesClassification.B01Pooled
open BulkDistinct BulkDistinct.Parameters

noncomputable def Phi (z : Parameters) : ℝ :=
  (z.HU+z.HW)*(-z.omega)+z.HR*z.f*(z.K-1+z.l)

def target1 (a E f l x c s v t : ℝ) : ℝ :=
  let e := 1+E
  let F := 1+f
  let S := 1+s
  let X := 1+x
  let N := F+l*v
  let g := f*t+v
  let Tn := (a+s)*N+l*F*S
  let Pn := X*(e*Tn+c*F*S)
  let Bn := Pn-F*S
  let S0n := X*e*Tn+x*c*F*S
  let Cn := Pn+f*S0n+g*Tn
  let VD := 1+l*(e*f+g)
  let D0n := (a-1)*VD*N*X*F+Bn*(x*l*f*F-N*X)
  let Lin := x*F*(1+l*g)+e*N*X
  let Ljn := f*x*F+f*e*N*X+g*N*X
  t*F*(e*N+Bn)*Cn*(VD*X*F+Ljn)+(v+F)*((e*N+Bn)*Cn*(Lin+Ljn)-g*E*D0n*c*F*S)

def target2 (a E f x c s g r m : ℝ) : ℝ :=
  let e := 1+E
  let F := 1+f
  let S := 1+s
  let X := 1+x
  let R := 1+r
  let Ln := r+m*R
  let Tn := a+s+Ln*S
  let Pn := X*(e*Tn+c*R*S)
  let Bn := Pn-R*S
  let S0n := X*e*Tn+x*c*R*S
  let Cn := Pn+f*S0n+g*Tn
  let Vn := R+Ln*(e*f+g)
  let D0n := (a-1)*Vn*X+Bn*(x*Ln*f-X)
  let Lin := x*(R+Ln*g)+e*X
  let Ljn := f*x*R+f*e*X+g*X
  (e+Bn)*Cn*(Vn*X+Ljn)*(g*Ln+F*r)+f*m*R*((e+Bn)*Cn*(Lin+Ljn)-g*E*D0n*c*R*S)

theorem target1_eq_root (a E f l x c s v t : ℝ) :
    target1 a E f l x c s v t = B01Phi.Chart1.n95 a E f l x c s v t := rfl

theorem target2_eq_root (a E f x c s g r m : ℝ) :
    target2 a E f x c s g r m = B01Phi.Chart2.n85 a E f x c s g r m := rfl

theorem HUpHW_eq (z : Parameters) : z.HU+z.HW=(z.e+z.b)*z.C3n*(z.VD+z.Lj) := by
  dsimp [HU,HW]; ring

theorem d0_lt_one {z : Parameters} (hz : Base z) (hC2 : 0<z.C2n) : z.d0<1 := by
  have hP := hz.P_pos
  have hT : 0<z.T := by
    have := hz.a0_nonneg; have := hz.k; have := hz.l; have := hz.p
    dsimp [T]; positivity
  have hid : z.C2n=z.P*(1-z.d0)-z.e*z.T := by dsimp [C2n,S0]; ring
  have he := hz.e
  have : 0<z.P*(1-z.d0) := by nlinarith only [hid,hC2,mul_pos he hT]
  have := (mul_pos_iff_of_pos_left hP).mp this
  linarith

theorem HR_eq (z : Parameters) :
    z.HR=(z.e+z.b)*z.C3n*(z.Li+z.Lj)-z.g*(z.e-1)*z.D0oldn*z.C2n := by
  dsimp [HR,HV,HW,C2n]; ring

theorem C2_eq (z : Parameters) : z.C2n=z.P*(1-z.d0)-z.e*z.T := by
  dsimp [C2n,S0]; ring

/-- Chart 1 identity: `target1 * (f*l) = N*X*F^3*S*Phi`. -/
theorem chart1_identity (z : Parameters) (hz : Base z) (hC2 : 0<z.C2n) :
    target1 z.a0 (z.e-1) z.f z.l (z.d0/(1-z.d0)) z.C2n (z.p/z.k)
        (z.g-z.f*(-z.omega/(z.l*z.f))) (-z.omega/(z.l*z.f))*(z.f*z.l)=
      (1+z.f+z.l*(z.g-z.f*(-z.omega/(z.l*z.f))))*(1+z.d0/(1-z.d0))*(1+z.f)^3*(1+z.p/z.k)*Phi z := by
  have hf := hz.f; have hl := hz.l; have hk := hz.k
  have hd1 : 0<1-z.d0 := sub_pos.mpr (d0_lt_one hz hC2)
  have hX0 : (1+z.d0/(1-z.d0))*(1-z.d0)=1 := by field_simp; ring
  have hx0 : z.d0/(1-z.d0)=z.d0*(1+z.d0/(1-z.d0)) := by field_simp; ring
  have hSk0 : (1+z.p/z.k)*z.k=z.K := by dsimp [K]; field_simp
  have hp0 : z.p/z.k*z.k=z.p := by field_simp
  have htau0 : z.l*z.f*(-z.omega/(z.l*z.f))=-((1+z.f)*(z.K-1)-z.l*z.g) := by
    field_simp; dsimp [omega]
  have hom0 : z.omega=(1+z.f)*(z.K-1)-z.l*z.g := rfl
  generalize htDef : -z.omega/(z.l*z.f)=t at *
  generalize hxDef : z.d0/(1-z.d0)=x at *
  generalize hsDef : z.p/z.k=s at *
  generalize hvDef : z.g-z.f*t=v at *
  generalize hFDef : 1+z.f=F at *
  generalize hSDef : 1+s=S at *
  generalize hXDef : 1+x=X at *
  generalize hNDef : F+z.l*v=N
  generalize hgDef : z.f*t+v=g
  generalize hTnDef : (z.a0+s)*N+z.l*F*S=Tn
  generalize hPnDef : X*(z.e*Tn+z.C2n*F*S)=Pn
  generalize hBnDef : Pn-F*S=Bn
  generalize hS0nDef : X*z.e*Tn+x*z.C2n*F*S=S0n
  generalize hCnDef : Pn+z.f*S0n+g*Tn=Cn
  generalize hVDDef : 1+z.l*(z.e*z.f+g)=VD
  generalize hD0nDef : (z.a0-1)*VD*N*X*F+Bn*(x*z.l*z.f*F-N*X)=D0n
  generalize hLinDef : x*F*(1+z.l*g)+z.e*N*X=Lin
  generalize hLjnDef : z.f*x*F+z.f*z.e*N*X+g*N*X=Ljn
  -- the generalized quantities, in actual coordinates
  have hg : g=z.g := by rw [← hgDef, ← hvDef]; ring
  have hN : N=F*z.K := by
    rw [← hNDef, ← hvDef]
    linear_combination (-1:ℝ)*htau0
  have hT : Tn=F*S*z.T := by
    rw [← hTnDef]; dsimp [T]
    linear_combination (z.a0+s)*hN-F*(z.a0+s)*hSk0+F*S*hp0
  have hP : z.P=X*(z.C2n+z.e*z.T) := by
    rw [C2_eq]; linear_combination (-z.P)*hX0
  have hPn : Pn=F*S*z.P := by
    rw [← hPnDef, hT, hP]; ring
  have hBn : Bn=N*z.b := by
    rw [← hBnDef, hPn, hN, ← hSk0]; dsimp [P]; ring
  have hS0n : S0n=F*S*z.S0 := by
    rw [← hS0nDef, hT]; dsimp [S0]
    rw [hP]; linear_combination F*S*z.C2n*hx0+F*S*z.e*z.T*hx0+(-(z.e*F*S*z.T))*hXDef
  have hCn : Cn=F*S*z.C3n := by
    rw [← hCnDef, hPn, hS0n, hT, hg]; dsimp [C3n]; ring
  have hVD : VD=z.VD := by rw [← hVDDef, hg]; dsimp [Parameters.VD]
  have hD0n : D0n=N*X*F*z.D0oldn := by
    rw [← hD0nDef, hVD, hBn]; dsimp [D0oldn]
    rw [hN]; linear_combination z.b*F*z.K*z.l*z.f*F*hx0
  have hLin : Lin=X*F*z.Li := by
    rw [← hLinDef, hg, hN]; dsimp [Li]; linear_combination F*(1+z.l*z.g)*hx0
  have hLjn : Ljn=X*F*z.Lj := by
    rw [← hLjnDef, hg, hN]; dsimp [Lj]; linear_combination z.f*F*hx0
  have hid : target1 z.a0 (z.e-1) z.f z.l x z.C2n s v t=
      t*F*(z.e*N+Bn)*Cn*(VD*X*F+Ljn)+(v+F)*((z.e*N+Bn)*Cn*(Lin+Ljn)-g*(z.e-1)*D0n*z.C2n*F*S) := by
    dsimp only [target1]
    rw [show (1:ℝ)+(z.e-1)=z.e by ring]
    rw [hFDef,hSDef,hXDef,hNDef,hgDef,hTnDef,hPnDef,hBnDef,hS0nDef,hCnDef,hVDDef,hD0nDef,hLinDef,hLjnDef]
  rw [hid, hBn, hCn, hVD, hLjn, hLin, hD0n, hg]
  have hkap : (v+F)*z.l=F*(z.K-1+z.l) := by
    rw [← hvDef]; linear_combination (-1:ℝ)*htau0
  have hUW := HUpHW_eq z
  have hR := HR_eq z
  dsimp only [Phi]
  rw [hUW, hR]
  linear_combination (N*X*F^2*S*(z.e+z.b)*z.C3n*(z.VD+z.Lj)*F)*(htau0+hom0)
    + (N*X*F^2*S*((z.e+z.b)*z.C3n*(z.Li+z.Lj)-z.g*(z.e-1)*z.D0oldn*z.C2n)*z.f)*hkap

/-- Chart 2 identity (`K < 1`): with `rho = (1-K)/K` and `lam = K-1+l`,
`target2 * K^3 = X*S*Phi`. -/
theorem chart2_identity (z : Parameters) (hz : Base z) (hC2 : 0<z.C2n) :
    target2 z.a0 (z.e-1) z.f (z.d0/(1-z.d0)) z.C2n (z.p/z.k) z.g ((1-z.K)/z.K) (z.K-1+z.l)*z.K^3=
      (1+z.d0/(1-z.d0))*(1+z.p/z.k)*Phi z := by
  have hf := hz.f; have hl := hz.l; have hk := hz.k
  have hK : 0<z.K := by have := hz.p; dsimp [K]; positivity
  have hd1 : 0<1-z.d0 := sub_pos.mpr (d0_lt_one hz hC2)
  have hX0 : (1+z.d0/(1-z.d0))*(1-z.d0)=1 := by field_simp; ring
  have hx0 : z.d0/(1-z.d0)=z.d0*(1+z.d0/(1-z.d0)) := by field_simp; ring
  have hSk0 : (1+z.p/z.k)*z.k=z.K := by dsimp [K]; field_simp
  have hp0 : z.p/z.k*z.k=z.p := by field_simp
  have hR0 : (1+(1-z.K)/z.K)*z.K=1 := by field_simp; ring
  have hr0 : (1-z.K)/z.K*z.K=1-z.K := by field_simp
  have hom0 : z.omega=(1+z.f)*(z.K-1)-z.l*z.g := rfl
  generalize hrDef : (1-z.K)/z.K=r at *
  generalize hmDef : z.K-1+z.l=m at *
  generalize hxDef : z.d0/(1-z.d0)=x at *
  generalize hsDef : z.p/z.k=s at *
  generalize hFDef : 1+z.f=F at *
  generalize hSDef : 1+s=S at *
  generalize hXDef : 1+x=X at *
  generalize hRDef : 1+r=R at *
  generalize hLnDef : r+m*R=Ln
  generalize hTnDef : z.a0+s+Ln*S=Tn
  generalize hPnDef : X*(z.e*Tn+z.C2n*R*S)=Pn
  generalize hBnDef : Pn-R*S=Bn
  generalize hS0nDef : X*z.e*Tn+x*z.C2n*R*S=S0n
  generalize hCnDef : Pn+z.f*S0n+z.g*Tn=Cn
  generalize hVnDef : R+Ln*(z.e*z.f+z.g)=Vn
  generalize hD0nDef : (z.a0-1)*Vn*X+Bn*(x*Ln*z.f-X)=D0n
  generalize hLinDef : x*(R+Ln*z.g)+z.e*X=Lin
  generalize hLjnDef : z.f*x*R+z.f*z.e*X+z.g*X=Ljn
  have hLn : Ln=z.l*R := by
    rw [← hLnDef, ← hmDef]; linear_combination hR0+hRDef
  have hT : Tn=R*S*z.T := by
    rw [← hTnDef, hLn]; dsimp [T]
    linear_combination (-(z.a0+s))*hR0-R*(z.a0+s)*hSk0+R*S*hp0
  have hP : z.P=X*(z.C2n+z.e*z.T) := by
    rw [C2_eq]; linear_combination (-z.P)*hX0
  have hPn : Pn=R*S*z.P := by rw [← hPnDef, hT, hP]; ring
  have hBn : Bn=z.b := by
    rw [← hBnDef, hPn]; dsimp [P]; linear_combination z.b*hR0+R*z.b*hSk0
  have hS0n : S0n=R*S*z.S0 := by
    rw [← hS0nDef, hT]; dsimp [S0]
    rw [hP]; linear_combination R*S*z.C2n*hx0+R*S*z.e*z.T*hx0+(-(z.e*R*S*z.T))*hXDef
  have hCn : Cn=R*S*z.C3n := by
    rw [← hCnDef, hPn, hS0n, hT]; dsimp [C3n]; ring
  have hVn : Vn=R*z.VD := by rw [← hVnDef, hLn]; dsimp [Parameters.VD]; ring
  have hD0n : D0n=X*R*z.D0oldn := by
    rw [← hD0nDef, hVn, hBn, hLn]; dsimp [D0oldn]
    linear_combination z.b*z.l*R*z.f*hx0+z.b*X*hR0
  have hLin : Lin=X*R*z.Li := by
    rw [← hLinDef, hLn]; dsimp [Li]
    linear_combination R*(1+z.l*z.g)*hx0+(-(z.e*X))*hR0
  have hLjn : Ljn=X*R*z.Lj := by
    rw [← hLjnDef]; dsimp [Lj]
    linear_combination z.f*R*hx0+(-(z.f*z.e*X+z.g*X))*hR0
  have hid : target2 z.a0 (z.e-1) z.f x z.C2n s z.g r m=
      (z.e+Bn)*Cn*(Vn*X+Ljn)*(z.g*Ln+F*r)+z.f*m*R*((z.e+Bn)*Cn*(Lin+Ljn)-z.g*(z.e-1)*D0n*z.C2n*R*S) := by
    dsimp only [target2]
    rw [show (1:ℝ)+(z.e-1)=z.e by ring]
    rw [hFDef,hSDef,hXDef,hRDef,hLnDef,hTnDef,hPnDef,hBnDef,hS0nDef,hCnDef,hVnDef,hD0nDef,hLinDef,hLjnDef]
  rw [hid, hBn, hCn, hVn, hLjn, hLin, hD0n, hLn]
  have hUW := HUpHW_eq z
  have hR := HR_eq z
  dsimp only [Phi]
  rw [hUW, hR]
  linear_combination
    (S*X*((z.e+z.b)*z.C3n*(z.VD+z.Lj))*R^2*z.K^2*z.g*z.l
      +S*X*((z.e+z.b)*z.C3n*(z.VD+z.Lj))*(-z.omega)*(R*z.K+1)
      +X*S*((z.e+z.b)*z.C3n*(z.Li+z.Lj)-z.g*(z.e-1)*z.D0oldn*z.C2n)*z.f*m*(R^2*z.K^2+R*z.K+1))*hR0
    +(S*X*((z.e+z.b)*z.C3n*(z.VD+z.Lj))*R^2*z.K^2*F)*hr0
    +(S*X*((z.e+z.b)*z.C3n*(z.VD+z.Lj))*R^2*z.K^2)*hom0
    +(-(X*S*((z.e+z.b)*z.C3n*(z.Li+z.Lj)-z.g*(z.e-1)*z.D0oldn*z.C2n)*z.f))*hmDef

end Maths.SixSpeciesClassification.B01Pooled
