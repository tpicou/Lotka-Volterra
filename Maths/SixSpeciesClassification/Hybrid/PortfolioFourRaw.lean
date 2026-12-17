import Maths.SixSpeciesClassification.Hybrid.PortfolioFour
import Mathlib.Tactic.Ring

/-! Point 2028, group 4. The rows below are those of the Schur complement
A of the two common residents T = {2,5}, in the order K = {0,1,3,4}.
The diagonal of M is one. Its allowed off-diagonal entries are
M03=c, M04=−d, M05=e, M12=−f, M13=−g, M15=−h, M20=−a, M21=b, M23=i,
M24=−j, M25=k, M35=−l, M45=m, M52=−n, M54=−p.

The inputs start at the scalar Schur equations. There is no assumption
of feasibility of the four faces or strict positivity of individual
weights or gains. The identification of the rows with the original
bordered determinants is a separate step. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFourRaw

set_option maxHeartbeats 0

private theorem pair {n k p z t : ℝ} (hd : 0 < 1+k*n) :
    n*((z+k*p*t)/(1+k*n)) = (n*z-p*t)/(1+k*n) + p*t := by
  rw [← mul_div_assoc, div_eq_iff hd.ne', add_mul, div_mul_cancel₀ _ hd.ne']
  ring

private theorem scaled {n p v Q x4 f g h x1 x3 : ℝ} (hv : n*v = Q+p*x4) :
    n*x1 + f*p*x4 - n*g*x3 + (f+h*n)*Q =
      n*(x1 - g*x3 + f*v + h*Q) := by
  calc
    _ = n*x1 - n*g*x3 + f*(Q+p*x4) + n*h*Q := by ring
    _ = _ := by rw [← hv]; ring

private theorem bound {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) : u ≤ u*(1+t) := by
  rw [mul_add, mul_one]
  exact le_add_of_nonneg_right (mul_nonneg hu ht)

private theorem weight {u t W : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hw : 0 < W) :
    0 ≤ u*(1+t)/W :=
  div_nonneg (hu.trans (bound hu ht)) hw.le

private theorem diff {x y z u v W d : ℝ} (hz : z = u*v) (hy : x-y = z/W) :
    d*(x-y) = u*d/W*v := by rw [hy,hz]; ring

private theorem row {W a b y : ℝ} (hw : 0 < W) (h : W*a-b ≤ 0)
    (hy : y = a - b/W) : y ≤ 0 := by
  rw [hy,sub_nonpos]
  exact (le_div_iff₀' hw).mpr (sub_nonpos.mp h)

/-- For u0,u1,u3,u4 the coefficients of H(37),H(38),H(44),H(52),
respectively, write W = ∑ᵢ uᵢ Aᵢᵢ and z = diag(u) A q. The last four
hypotheses are the scalar inequalities W A q − A z ≤ 0. This is the
Schur expression for Lq divided by the common positive factor 1+kn.

V,Q are coordinates 2,5 of M[T,T]⁻¹ M[T,K] q, and U,P are the
corresponding coordinates for z. The proof rescales coordinate 1 by n
in both q and y = q − z/W. It also covers n = 0. -/
theorem raw
    {a b c d e f g h i j k l m n p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    {q0 q1 q3 q4 u0 u1 u3 u4 W Q V z0 z1 z3 z4 P U : ℝ}
    (hq0 : 0 < q0) (hq1 : 0 < q1) (hq3 : 0 < q3) (hq4 : 0 < q4)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (hu : 0 < u0 + u1 + u3 + u4)
    (eqW : W = u0*(1+e*(n*a/(1+k*n))) + u1*(1+(f+h*n)*(b/(1+k*n))) +
      u3*(1+l*(n*i/(1+k*n))) + u4*(1+m*((n*j+p)/(1+k*n))))
    (eqQ : Q = (n*(-a*q0 + b*q1 + i*q3 - j*q4) - p*q4)/(1+k*n))
    (eqV : V = (-a*q0 + b*q1 + i*q3 - j*q4 + k*p*q4)/(1+k*n))
    (ez0 : z0 = u0*(q0 + c*q3 - d*q4 - e*Q))
    (ez1 : z1 = u1*(q1 - g*q3 + f*V + h*Q))
    (ez3 : z3 = u3*(q3 + l*Q))
    (ez4 : z4 = u4*(q4 - m*Q))
    (eqP : P = (n*(-a*z0 + b*z1 + i*z3 - j*z4) - p*z4)/(1+k*n))
    (eqU : U = (-a*z0 + b*z1 + i*z3 - j*z4 + k*p*z4)/(1+k*n))
    (r0 : W*(q0 + c*q3 - d*q4 - e*Q) - (z0 + c*z3 - d*z4 - e*P) ≤ 0)
    (r1 : W*(q1 - g*q3 + f*V + h*Q) - (z1 - g*z3 + f*U + h*P) ≤ 0)
    (r3 : W*(q3 + l*Q) - (z3 + l*P) ≤ 0)
    (r4 : W*(q4 - m*Q) - (z4 - m*P) ≤ 0) : False := by
  have hD : 0 < 1+k*n := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk hn)
  have ha' := div_nonneg (mul_nonneg hn ha) hD.le
  have hb' := div_nonneg hb hD.le
  have hi' := div_nonneg (mul_nonneg hn hi) hD.le
  have hj' := div_nonneg (add_nonneg (mul_nonneg hn hj) hp) hD.le
  have hh' := add_nonneg hf (mul_nonneg hh hn)
  have d0 := mul_nonneg he ha'
  have d1 := mul_nonneg hh' hb'
  have d3 := mul_nonneg hl hi'
  have d4 := mul_nonneg hm hj'
  have hW : 0 < W := by
    rw [eqW]
    exact lt_of_lt_of_le hu (add_le_add (add_le_add
      (add_le_add (bound hu0 d0) (bound hu1 d1)) (bound hu3 d3)) (bound hu4 d4))
  have vq : n*V = Q + p*q4 := by rw [eqV,eqQ]; exact pair hD
  have vz : n*U = P + p*z4 := by rw [eqU,eqP]; exact pair hD
  have vy : n*(V-U/W) = (Q-P/W) + p*(q4-z4/W) := by
    rw [mul_sub,← mul_div_assoc,vq,vz]
    ring
  refine PortfolioFour.reduced ha' hb' hi' hj' he hh' hl hm hc hd
    (mul_nonneg hf hp) (mul_nonneg hn hg)
    (y0 := q0-z0/W) (y1 := n*(q1-z1/W)) (y3 := q3-z3/W) (y4 := q4-z4/W)
    (Q := Q) (R := Q-P/W) hq0 (mul_nonneg hn hq1.le) ?_ hq3 hq4
    (weight hu0 d0 hW) (weight hu1 d1 hW) (weight hu3 d3 hW) (weight hu4 d4 hW)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hz
    have zero := (mul_eq_zero.mp hz).resolve_right hq1.ne'
    rw [zero,zero_mul,zero_div]
  · rw [← add_div,← add_div,← add_div,← eqW]
    exact div_self hW.ne'
  · rw [eqQ]
    ring
  · rw [eqQ,eqP]
    ring
  · exact diff ez0 (by ring)
  · rw [scaled vq]
    exact diff (z := n*z1) (by rw [ez1]; ring) (by ring)
  · exact diff ez3 (by ring)
  · exact diff ez4 (by ring)
  · exact row hW r0 (by ring)
  · rw [scaled vy]
    exact mul_nonpos_of_nonneg_of_nonpos hn (row hW r1 (by ring))
  · exact row hW r3 (by ring)
  · exact row hW r4 (by ring)

open Lean Elab Command in
run_cmd do
  for decl in #[``raw] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioFourRaw
