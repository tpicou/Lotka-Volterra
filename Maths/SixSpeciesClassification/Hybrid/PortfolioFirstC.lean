import Maths.SixSpeciesClassification.Hybrid.PortfolioFirstData

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFirst
open Maths.Counterexample
open PortfolioFourResident
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

/-- At support 44 the weighted fifth residual cannot be negative.
No individual gain or weight is assumed strictly positive. -/
theorem c_nonneg
    {a b i g l m n p H F Z X Y R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : 0 ≤ i) (hg : 0 ≤ g)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hH : 0 < H) (hF : 0 ≤ F) (hZ : 0 ≤ Z) (hX : X = H + b*F)
    (hY : 0 ≤ Y) (hR : 0 < R)
    {x y s v A B C D ua ub uc ud va jd : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hv : 0 < v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (sum : A+B+C+D = 1)
    (ja : jd ≤ D*x)
    (aa : X*ua ≤ n*(a*x-(i+b*g)*s)*A + Y*va)
    (av : va < 0 → 0 < ua ∧ 0 ≤ va + m*ua)
    (au : ua < 0 → -X*ua ≤ n*(i+b*g)*A*s)
    (cc : (H+n*i*l)*uc = (n*(a*x-b*y)+Z*v)*C)
    (dd : R*ud ≤ n*(a*jd-(b*y+i*s)*D))
    (r1 : n*((1-A)*y-g*((1-C-A)*s+l*uc)) - F*(ub+uc+ud) +
      p*((B+C)*v-m*ud) ≤ 0)
    (r3 : (1-C)*s+l*uc ≤ l*(ua+ub+uc+ud))
    (r4 : va+(B+C)*v-m*ud+m*(ua+ub+uc+ud) ≤ 0) : 0 ≤ uc := by
  by_contra! neg
  have cg : 0 < H+n*i*l := by positivity
  have cneg := mul_neg_of_pos_of_neg cg neg
  have nc : n*(a*x-b*y)*C < 0 := by
    linarith only [cc,cneg,mul_nonneg (mul_nonneg hZ hv.le) hC]
  have cn : 0 < C := by
    rcases hC.eq_or_lt with h|h
    · rw [← h,mul_zero] at nc
      exact (lt_irrefl _ nc).elim
    · exact h
  have nn : 0 < n := by
    rcases hn.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul] at nc
      exact (lt_irrefl _ nc).elim
    · exact h
  have less : a*x < b*y := by
    by_contra! bad
    exact (not_lt.mpr (mul_nonneg (mul_nonneg hn (sub_nonneg.mpr bad)) hC)) nc
  have dneg : ud ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hR
    refine dd.trans (mul_nonpos_of_nonneg_of_nonpos hn ?_)
    linarith only [mul_le_mul_of_nonneg_left ja ha, mul_le_mul_of_nonneg_right less.le hD,
      mul_nonneg (mul_nonneg hi hs.le) hD]
  have bc := mul_pos (add_pos_of_nonneg_of_pos hB cn) hv
  have out : 0 < (B+C)*v-m*ud :=
    sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hm dneg).trans_lt bc)
  have q1 := mul_pos (show 0 < 1-A by linarith only [sum,hB,cn,hD]) hy
  have aux := mul_nonneg hp out.le
  have xx : 0 < X := by rw [hX]; positivity
  rcases le_or_gt (va+(B+C)*v-m*ud) 0 with small|large
  · have van : va < 0 := by linarith only [small,out]
    obtain ⟨uap,az⟩ := av van
    have bys : b*g*s < a*x := by
      by_contra! hh
      have a0 : a*x-(i+b*g)*s ≤ 0 := by linarith only [hh,mul_nonneg hi hs.le]
      linarith only [aa,mul_pos xx uap,mul_nonpos_of_nonneg_of_nonpos hY van.le,
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn a0) hA]
    have sy : g*s < y := by
      by_contra! hy'
      linarith only [less,bys,mul_le_mul_of_nonneg_left hy' hb]
    have u0 : ub+uc < 0 := by
      by_contra! bad
      linarith only [az,bc,r4,mul_nonneg hm bad]
    have left : 0 < (1-A)*y-g*((1-C-A)*s+l*uc) := by
      have step : (1-C-A)*s+l*uc ≤ (1-A)*s := by
        linarith only [mul_nonneg hC hs.le, mul_nonpos_of_nonneg_of_nonpos hl neg.le]
      linarith only [mul_le_mul_of_nonneg_left step hg,
        mul_pos (show 0 < 1-A by linarith only [sum,hB,cn,hD]) (sub_pos.mpr sy)]
    linarith only [r1,aux,mul_pos nn left,
      mul_nonpos_of_nonneg_of_nonpos hF (add_nonpos u0.le dneg)]
  · have u0 : ua+ub+uc+ud < 0 := by
      by_contra! bad
      linarith only [large,r4,mul_nonneg hm bad]
    have t0 := r3.trans (mul_nonpos_of_nonneg_of_nonpos hl u0.le)
    have lhs : n*((1-A)*y+g*A*s) ≤ F*(ub+uc+ud) := by
      linarith only [r1,aux,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn hg) t0]
    have uap : ua < 0 := by
      by_contra! bad
      linarith only [lhs, mul_pos nn q1, mul_nonneg (mul_nonneg (mul_nonneg hn hg) hA) hs.le,
        mul_nonpos_of_nonneg_of_nonpos hF (show ub+uc+ud ≤ 0 by linarith only [u0,bad])]
    have an : 0 < A := by
      by_contra! bad
      linarith only [au uap, mul_neg_of_pos_of_neg xx uap,
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hn (add_nonneg hi (mul_nonneg hb hg))) bad) hs.le]
    have bound : n*((1-A)*y+g*A*s) ≤ -F*ua := by
      linarith only [lhs, mul_nonpos_of_nonneg_of_nonpos hF u0.le]
    have step : X*(1-A)*y ≤ F*i*A*s := by
      apply le_of_mul_le_mul_left _ nn
      rw [hX] at xx ⊢
      have au' := au uap
      rw [hX] at au'
      linarith only [mul_le_mul_of_nonneg_left bound xx.le,mul_le_mul_of_nonneg_left au' hF,
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn hH.le) hg) hA) hs.le]
    have lo : b*C*y < i*A*s := by
      by_contra! bad
      rw [hX] at step
      have ac : C ≤ 1-A := by linarith only [sum,hB,hD]
      linarith only [step,mul_le_mul_of_nonneg_left bad hF,mul_pos hH q1,
        mul_le_mul_of_nonneg_right ac (mul_nonneg (mul_nonneg hb hF) hy.le)]
    have cx : A ≤ 1-C := by linarith only [sum,hB,hD]
    linarith only [mul_nonpos_of_nonneg_of_nonpos cg.le t0,
      congrArg (fun u : ℝ => l*u) cc, mul_pos (mul_pos hH an) hs,
      mul_le_mul_of_nonneg_right cx (mul_nonneg cg.le hs.le),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn hl) (sub_nonpos.mpr lo.le),
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hl hn) ha) hx.le) hC,
      mul_nonneg (mul_nonneg (mul_nonneg hl hZ) hv.le) hC]

open Lean Elab Command in
run_cmd do
  for decl in #[``c_nonneg] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioFirst
