import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar helpers for the common 1952, 1041 and 1697 face problem.
All species interactions are allowed to vanish. The lower sums T and L
are signed. The comparison at row 4 does not require T to be nonnegative.
The formulas for the inputs are derived in FRONTIER.md. -/
namespace Maths.SixSpeciesClassification.Hybrid.Frontier30
noncomputable section
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Occupancy of mask 37 will give the conditional inequality on its
row 3. Here P = 1 + a*f and W = h + f*d. -/
theorem z_pos {P W f c ν k i j v z : ℝ}
    (hP : 0 < P) (hW : 0 ≤ W) (hν : 0 ≤ ν)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (switch : c*ν = 0) (face : P*v + W*z = P - f*c)
    (row : 1+i+j + ν*(v-1) - k*z ≤ 0) : 0 < z := by
  have row' := mul_nonpos_of_nonneg_of_nonpos hP.le row
  have eq : P*(1+i+j + ν*(v-1) - k*z) =
      P*(1+i+j) - (P*k+ν*W)*z := by
    have e : ν*(P*v + W*z) = ν*(P - f*c) := congrArg (fun a => ν*a) face
    have fz : f*(c*ν) = 0 := by rw [switch,mul_zero]
    linarith only [e,fz]
  have pp := mul_pos hP (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos hi) hj)
  apply lt_of_mul_lt_mul_left _ (add_nonneg (mul_nonneg hP.le hk) (mul_nonneg hν hW))
  linarith only [row',eq,pp]

/-- The two lower resident equations and the two switch constraints.
Only c*T needs a sign. The result does not divide by τ or α. -/
theorem lower {i j k l m n o p c ε ν α D T L τ : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (ho : 0 ≤ o) (hp : 0 ≤ p)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (ha : 0 ≤ α)
    (hD : 0 ≤ D) (cv : c*ν = 0) (pe : p*ε = 0)
    (res3 : T + j*L = i*α + k*D - ν*τ) (res4 : L = l*T - ε*α)
    (row5 : D + m*α + o*T + p*L ≤ n*τ) :
    0 ≤ c*T ∧ (0 < D → 0 < τ) := by
  have ht : (1+j*l)*T = (i+j*ε)*α+k*D-ν*τ := by
    have eq : j*L = j*(l*T-ε*α) := congrArg (fun x => j*x) res4
    linarith only [res3,eq]
  have coef := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hj hl)
  have pos := add_nonneg (mul_nonneg (add_nonneg hi (mul_nonneg hj hε)) ha) (mul_nonneg hk hD)
  constructor
  · apply le_of_mul_le_mul_left _ coef
    rw [mul_zero]
    have he : (1+j*l)*(c*T) = c*((i+j*ε)*α+k*D) := by
      have eq : c*((1+j*l)*T) = c*((i+j*ε)*α+k*D-ν*τ) := congrArg (fun x => c*x) ht
      have z : (c*ν)*τ = 0 := by rw [cv,zero_mul]
      linarith only [eq,z]
    rw [he]
    exact mul_nonneg hc pos
  · intro d
    by_contra! bad
    have t : 0 ≤ T := by
      apply le_of_mul_le_mul_left _ coef
      rw [mul_zero,ht]
      exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hν bad) pos)
    have eq : p*L = p*l*T := by
      rw [res4,mul_sub,← mul_assoc,← mul_assoc,pe,zero_mul,sub_zero]
    have bound := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg d (mul_nonneg hm ha)) (mul_nonneg ho t))
      (mul_nonneg (mul_nonneg hp hl) t)
    rw [eq] at row5
    exact (mul_nonpos_of_nonneg_of_nonpos hn bad).not_gt (lt_of_lt_of_le bound row5)

/-- Directly compare α*(1+X) with twice the lower population of species 3.
No estimate of ν*τ or sign of T is required. -/
theorem row_four {α β γ δ X T L ε l e y Z : ℝ}
    (ha : 0 < α) (hb : 0 ≤ β) (hg : 0 ≤ γ)
    (dominance : β+γ < δ) (live3 : 0 < α+T) (live4 : 0 < α+L)
    (res4 : L = l*T - ε*α) (hl : 0 ≤ l) (hε : 0 ≤ ε)
    (live38 : 0 < 1+e*y) (live42 : 0 < 1+e*Z)
    (row4 : (1+l*X+ε*e*Z)*δ + (1-l-ε)*β + (1-l+ε*e*y)*γ ≤ 0) :
    α*(1+X) < 2*(α+T) := by
  have hd := lt_of_le_of_lt (add_nonneg hb hg) dominance
  have h1 := mul_nonneg hε (add_nonneg (mul_nonneg live38.le hg) (mul_nonneg live42.le hd.le))
  have compare : l*(X*δ-(β+γ)) ≤ (ε-1)*(β+γ+δ) := by
    linarith only [row4,h1]
  have strict : (ε-1)*α < l*T := by
    linarith only [res4,live4]
  have h2 := mul_le_mul_of_nonneg_left compare ha.le
  have h3 := mul_lt_mul_of_pos_right strict (add_pos_of_nonneg_of_pos (add_nonneg hb hg) hd)
  have step : (α*X-T)*δ < (α+T)*(β+γ) := by
    apply lt_of_mul_lt_mul_left _ hl
    linarith only [h2,h3]
  have tail := lt_trans step (mul_lt_mul_of_pos_left dominance live3)
  have lt : α*X-T < α+T := lt_of_mul_lt_mul_right tail hd.le
  linarith only [lt]

/-- End of the exclusion. The upper identities are the equations for
coordinate 5 on masks 38 and 42 after solving coordinate 1. -/
theorem finish {α β γ δ m e n o p X T Z w y v : ℝ}
    (ha : 0 < α) (hb : 0 ≤ β) (hg : 0 ≤ γ)
    (hm : 0 ≤ m) (he : 0 ≤ e) (hn : 0 ≤ n) (ho : 0 ≤ o)
    (dominance : β+γ < δ) (hv : 0 < v) (zy : y < Z)
    (res38 : (1+m*e)*y = n*(w-1)-o-p)
    (res42 : (1+m*e)*Z = -n+o*X-p)
    (lowerBound : o*(α+T) < n*(α*v))
    (upperBound : α*(1+X) < 2*(α+T))
    (mass : v*δ ≤ (w-v)*γ) : False := by
  have h := mul_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hm he)) (sub_pos.mpr zy)
  have nw : n*w < o*(1+X) := by linarith only [res38,res42,h]
  have wv : w < 2*v := by
    apply lt_of_mul_lt_mul_left _ (mul_nonneg hn ha.le)
    linarith only [mul_lt_mul_of_pos_left nw ha, mul_le_mul_of_nonneg_left upperBound.le ho,lowerBound]
  have gd := lt_of_le_of_lt (le_add_of_nonneg_left hb) dominance
  linarith only [mass,mul_le_mul_of_nonneg_right wv.le hg,mul_lt_mul_of_pos_left gd hv]

open Lean Elab Command in
run_cmd do
  for decl in #[``z_pos, ``lower, ``row_four, ``finish] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Frontier30
