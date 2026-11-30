import Maths.SixSpeciesClassification.RectangleEndpoints

/-! Physical endpoint and source53 compensation from the preceding27-class
batch. These theorems prove sign consequences and strict comparisons, not only
ring identities. Literal matrix reconstruction, source-family selection and
the global dynamical reduction remain separate verification obligations. -/
namespace Maths.SixSpeciesClassification.PhysicalSourceEndpoint

/-- Positivity of the actual comparison numerator excludes the nonphysical
algebraic endpoint ubar≤-1. No equilibrium at that endpoint is postulated. -/
theorem endpoint_resident_bound (T i f g r z N ubar vbar Ibar : ℝ)
    (hT : 0 < T) (hi : 0 < i) (hz : 0 ≤ z)
    (hr : r < 1) (hphysical : f*r+g < 1) (hI : 0 < Ibar)
    (hN : N=T+i*f) (hv : vbar=T-i*ubar)
    (hIdef : Ibar=N*r+i*g-(1+N*z)*vbar)
    (hNpos : 0 < N) : -1 < ubar := by
  by_contra hn
  have hu : ubar ≤ -1 := le_of_not_gt hn
  have hmul := mul_le_mul_of_nonneg_left hu (le_of_lt hi)
  have hvbound : T+i ≤ vbar := by linarith only [hv, hmul]
  have hvpos : 0 < vbar := by linarith only [hT, hi, hvbound]
  have hnonneg : 0 ≤ N*z*vbar := by positivity
  have hupper : Ibar ≤ N*r+i*g-(T+i) := by nlinarith only [hIdef, hnonneg, hvbound]
  have hrscaled := mul_lt_mul_of_pos_left hr hT
  have hphysscaled := mul_lt_mul_of_pos_left hphysical hi
  have hNr := congrArg (fun x : ℝ => x*r) hN
  nlinarith only [hupper, hrscaled, hphysscaled, hNr, hI]

/-- The endpoint resident bound gives the strict f-bound used in source53. -/
theorem source53_f_bound (Q ubar e g T F i : ℝ)
    (hQ : 0 < Q) (hu : -1 < ubar)
    (hid : Q*(1+ubar)=e*g*(1+i+T)-F) : F < e*g*(1+i+T) := by
  have hp := mul_pos hQ (show 0 < 1+ubar by linarith only [hu])
  linarith only [hid, hp]

/-- The potentially competing terms at the source53 endpoint have a strictly
positive remainder, as a consequence of the physical f-bound. -/
theorem source53_endpoint_positive
    (alpha f Dsrc C0 C1 beta53 r d e i z T g P0 h F : ℝ)
    (ha : 0 < alpha) (hf : 0 < f) (hD : 0 < Dsrc)
    (hr : 0 < r) (hd : 0 < d) (he : 0 < e) (hi : 0 < i)
    (hz : 0 < z) (hg : 0 < g) (hP : 0 < P0) (hh : 0 < h)
    (hT : T=h+alpha) (hF : F<e*g*(1+i+T))
    (hid : f*Dsrc*(C0+C1*beta53)=
      alpha*f*(r*(d+e*i)+z*i)+alpha*T*(r*e+z*(1+d*g))+
      alpha*P0-h*F+T*g*e*(1+i+h)) : 0 < C0+C1*beta53 := by
  have hTp : 0 < T := by rw [hT]; positivity
  have hFscaled := mul_lt_mul_of_pos_left hF hh
  have hidentity : T*g*e*(1+i+h)-h*(e*g*(1+i+T))=alpha*e*g*(1+i) := by
    rw [hT]
    ring
  have hremain : 0 < alpha*e*g*(1+i) := by positivity
  have hcomp : 0 < -h*F+T*g*e*(1+i+h) := by nlinarith only [hFscaled, hidentity, hremain]
  have hrest : 0 < alpha*f*(r*(d+e*i)+z*i)+alpha*T*(r*e+z*(1+d*g))+alpha*P0 := by positivity
  have hp : 0 < f*Dsrc*(C0+C1*beta53) := by linarith only [hid, hcomp, hrest]
  exact (mul_pos_iff_of_pos_left (mul_pos hf hD)).mp hp

/-- The weak mean row3 inequality, a physical mixture interval and the two
proved endpoint signs imply the actual source comparison. -/
theorem source53_compensation (alpha h i T f F P0 gamma beta beta53 C0 C1 GA UA e g : ℝ)
    (hf : 0 < f) (hTpos : 0 < T) (hbeta : 0 ≤ beta) (hbetaUpper : beta ≤ beta53)
    (hbeta53 : 0 < beta53) (hC0 : 0 < C0) (hendpoint : 0 < C0+C1*beta53)
    (hT : T=h+alpha) (hF : F+P0=f)
    (hC0def : f*C0=f*(1+i)+T*P0) (hC1def : f*C1=T*g*e-f)
    (hmean : -F+f*gamma+g*e*beta ≤ 0)
    (hactual : alpha*GA-UA=alpha+1+h+i-T*gamma-beta) : UA < alpha*GA := by
  have haffine : 0 < C0+C1*beta := by
    have hp := RectangleEndpoints.affine_positive_between C1 C0 0 beta53 beta
      hbeta53 hbeta hbetaUpper (by simpa using hC0) (by nlinarith only [hendpoint])
    nlinarith only [hp]
  have hmeanscaled := mul_le_mul_of_nonneg_left hmean (le_of_lt hTpos)
  have hactualscaled := congrArg (fun x : ℝ => f*x) hactual
  have hC1scaled := congrArg (fun x : ℝ => beta*x) hC1def
  have hFscaled := congrArg (fun x : ℝ => T*x) hF
  have hTscaled := congrArg (fun x : ℝ => f*x) hT
  have hbound : f*(C0+C1*beta) ≤ f*(alpha*GA-UA) := by
    nlinarith only [hmeanscaled, hactualscaled, hC0def, hC1scaled, hFscaled, hTscaled]
  have hpositive : 0 < f*(alpha*GA-UA) := lt_of_lt_of_le (mul_pos hf haffine) hbound
  have hgap := (mul_pos_iff_of_pos_left hf).mp hpositive
  linarith only [hgap]

/-- Compose the physical terminal argument with the full source53 mixture
comparison. Neither the strict f-bound nor the endpoint sign is assumed. -/
theorem source53_from_physical_endpoint
    (alpha h i T f g r z N ubar vbar Ibar Q F P0 d e Dsrc gamma beta beta53 C0 C1 GA UA : ℝ)
    (ha : 0 < alpha) (hh : 0 < h) (hi : 0 < i) (hf : 0 < f)
    (hg : 0 < g) (hrpos : 0 < r) (hz : 0 < z) (hQ : 0 < Q)
    (hP : 0 < P0) (hd : 0 < d) (he : 0 < e) (hD : 0 < Dsrc)
    (hr : r < 1) (hphysical : f*r+g < 1) (hI : 0 < Ibar)
    (hT : T=h+alpha) (hN : N=T+i*f) (hv : vbar=T-i*ubar)
    (hIdef : Ibar=N*r+i*g-(1+N*z)*vbar)
    (hresident : Q*(1+ubar)=e*g*(1+i+T)-F)
    (hbeta : 0 ≤ beta) (hbetaUpper : beta ≤ beta53) (hbeta53 : 0 < beta53)
    (hF : F+P0=f) (hC0def : f*C0=f*(1+i)+T*P0)
    (hC1def : f*C1=T*g*e-f) (hmean : -F+f*gamma+g*e*beta ≤ 0)
    (hactual : alpha*GA-UA=alpha+1+h+i-T*gamma-beta)
    (hendpoint : f*Dsrc*(C0+C1*beta53)=
      alpha*f*(r*(d+e*i)+z*i)+alpha*T*(r*e+z*(1+d*g))+
      alpha*P0-h*F+T*g*e*(1+i+h)) : UA < alpha*GA := by
  have hTp : 0 < T := by rw [hT]; positivity
  have hNp : 0 < N := by rw [hN]; positivity
  have hub := endpoint_resident_bound T i f g r z N ubar vbar Ibar
    hTp hi (le_of_lt hz) hr hphysical hI hN hv hIdef hNp
  have hFbound := source53_f_bound Q ubar e g T F i hQ hub hresident
  have hep := source53_endpoint_positive alpha f Dsrc C0 C1 beta53 r d e i z T g P0 h F
    ha hf hD hrpos hd he hi hz hg hP hh hT hFbound hendpoint
  have hC0 : 0 < C0 := (mul_pos_iff_of_pos_left hf).mp
    (by rw [hC0def]; positivity)
  exact source53_compensation alpha h i T f F P0 gamma beta beta53 C0 C1 GA UA e g
    hf hTp hbeta hbetaUpper hbeta53 hC0 hep hT hF hC0def hC1def hmean hactual

/-- Physical resident bounds make the coefficient of the finite affine
comparison positive; no limiting coefficient realization is used. -/
theorem endpoint_product (GA B0 Khat Lhat UA E Ihat M alpha d f : ℝ)
    (hGA : 0 < GA) (hB : 0 < B0) (_hU : 0 < UA) (hE : 0 < E)
    (hI : 0 < Ihat) (hM : 0 < M) (ha : 0 < alpha)
    (hdf : E<d*f) (hK : d*alpha*f*M<Khat) (hL : 1<Lhat)
    (hsource : UA<alpha*GA) (hBcmp : Ihat<B0) : UA*E*Ihat*M < GA*B0*Khat*Lhat := by
  have hdfpos : 0 < d*f := lt_trans hE hdf
  have hbase : 0 < d*alpha*f*M := by
    have hp := mul_pos (mul_pos hdfpos ha) hM
    nlinarith only [hp]
  have hKpos : 0 < Khat := lt_trans hbase hK
  have hecmp := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdf ha) hM
  have hKL := mul_lt_mul_of_pos_left hL hKpos
  have hgap : 0 < Khat*Lhat-alpha*E*M := by nlinarith only [hecmp, hK, hKL]
  have hgap2 : 0 < B0-Ihat := sub_pos.mpr hBcmp
  have hgap3 : 0 < alpha*GA-UA := sub_pos.mpr hsource
  have hsum : 0 < GA*B0*(Khat*Lhat-alpha*E*M)+
      GA*(B0-Ihat)*alpha*E*M+(alpha*GA-UA)*E*Ihat*M := by positivity
  nlinarith only [hsum]

/-- Positivity of both affine coefficients proves the comparison at the
actual finite parameter ell. All denominators are explicitly positive. -/
theorem finite_affine_gap (D c ell GA B0 K0 L0 UA E I0 M Kconst Iconst Khat Lhat Ihat : ℝ)
    (hD : 0 < D) (hc : 0 < c) (hl : 0 ≤ ell)
    (hGA : 0 < GA) (hB : 0 < B0) (hU : 0 < UA) (hE : 0 < E)
    (hM : 0 < M) (hKc : 0 < Kconst) (hIc : Iconst < 0) (hL : 0 < Lhat)
    (hgap : UA*E*Ihat*M < GA*B0*Khat*Lhat)
    (hKdef : D*K0=Kconst+ell*c*Khat)
    (hIdef : D*I0=Iconst+ell*Ihat) (hLdef : c*L0=Lhat) :
    UA*E*I0*M < GA*B0*K0*L0 := by
  have hid : D*c*(GA*B0*K0*L0-UA*E*I0*M)=
      GA*B0*Kconst*Lhat-c*UA*E*Iconst*M+
      ell*c*(GA*B0*Khat*Lhat-UA*E*Ihat*M) := by
    calc
      _ = GA*B0*(D*K0)*(c*L0)-c*UA*E*(D*I0)*M := by ring
      _ = _ := by rw [hKdef, hIdef, hLdef]; ring
  have hgapp := sub_pos.mpr hgap
  have hIcneg : 0 < -Iconst := neg_pos.mpr hIc
  have hterm : 0 < GA*B0*Kconst*Lhat+c*UA*E*(-Iconst)*M+
      ell*c*(GA*B0*Khat*Lhat-UA*E*Ihat*M) := by positivity
  have hscaled : 0 < (D*c)*(GA*B0*K0*L0-UA*E*I0*M) := by nlinarith only [hid, hterm]
  have hp := (mul_pos_iff_of_pos_left (mul_pos hD hc)).mp hscaled
  linarith only [hp]

end Maths.SixSpeciesClassification.PhysicalSourceEndpoint
