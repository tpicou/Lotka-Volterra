import Maths.SixSpeciesClassification.Hybrid.PortfolioFirstData

/-! The final scalar contradiction allows either sign of the block-D sum.
The two estimates on the mass of block B use the positive diagonal
terms, so no lower bound on any interaction is needed. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioSigned
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem finish
    {a d e l m n H Z : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hH : 0 < H) (hZ : 0 ≤ Z)
    {x s v A B C D ua ub uc ud va jd : ℝ}
    (hx : 0 < x) (hs : 0 < s) (hv : 0 < v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (sum : A+B+C+D = 1)
    (za : A = 0 → ua = 0 ∧ va = 0)
    (zb : B = 0 → ub = 0) (zd : D = 0 → ud = 0)
    (zc : C = 0 → uc = 0)
    (aup : 0 ≤ ua → va ≤ 0 → H*ua ≤ n*a*A*x+Z*va)
    (aa : -(H+m*Z)*va ≤ n*m*a*A*x)
    (bb : (H+n*a*e)*ub ≤ (n*a*d*v+Z*v)*B)
    (cc : 0 ≤ uc)
    (dd : (H+m*Z)*ud ≤ n*a*jd)
    (r0 : (A+C)*x+jd+d*B*v-d*(va+(B+C)*v-m*ud)+e*(ua+uc+ud) ≤ 0)
    (r3 : (1-C)*s+l*uc ≤ l*(ua+ub+uc+ud))
    (r4 : va+(B+C)*v-m*ud+m*(ua+ub+uc+ud) ≤ 0) : False := by
  have hR : 0 < H+m*Z := add_pos_of_pos_of_nonneg hH (mul_nonneg hm hZ)
  have hE : 0 < H+n*a*e := add_pos_of_pos_of_nonneg hH (mul_nonneg (mul_nonneg hn ha) he)
  have rest : 0 < 1-C := by
    by_contra! bad
    obtain ⟨az,vz⟩ := za (by linarith only [bad,sum,hA,hB,hD])
    have bz := zb (by linarith only [bad,sum,hA,hB,hD])
    have dz := zd (by linarith only [bad,sum,hA,hB,hD])
    have pos := mul_pos (by linarith only [bad,hB] : 0 < B+C) hv
    rw [az,vz,bz,dz] at r4
    linarith only [r4,pos,mul_nonneg hm cc]
  have U : 0 < ua+ub+uc+ud := by
    by_contra! bad
    linarith only [r3,mul_pos rest hs,mul_nonneg hl cc,mul_nonpos_of_nonneg_of_nonpos hl bad]
  have V : va+(B+C)*v-m*ud ≤ 0 := by linarith only [r4,mul_nonneg hm U.le]
  let P := (A+C)*x+jd
  have upper : (H+m*Z)*(B*v) ≤ n*m*a*P := by
    dsimp only [P]
    linarith only [aa,mul_le_mul_of_nonneg_left dd hm,
      mul_nonpos_of_nonneg_of_nonpos hR.le V,
      mul_nonneg hR.le (mul_nonneg hC hv.le),
      mul_nonneg (mul_nonneg (mul_nonneg hn hm) ha) (mul_nonneg hC hx.le)]
  have pos : 0 < P := by
    by_contra! bad
    have non : n*m*a*P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hn hm) ha) bad
    have bc : B+C ≤ 0 := by
      by_contra! g
      dsimp only [P] at non
      linarith only [non,mul_pos hR (mul_pos g hv),aa,
        mul_le_mul_of_nonneg_left dd hm,mul_nonpos_of_nonneg_of_nonpos hR.le V,
        mul_nonneg (mul_nonneg (mul_nonneg hn hm) ha) (mul_nonneg hC hx.le)]
    have bz := zb (by linarith only [bc,hB,hC])
    have cz := zc (by linarith only [bc,hB,hC])
    have j : jd ≤ 0 := by
      dsimp only [P] at bad
      linarith only [bad,mul_nonneg (add_nonneg hA hC) hx.le]
    have d0 : ud ≤ 0 := nonpos_of_mul_nonpos_right
      (dd.trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn ha) j)) hR
    have v0 : va ≤ 0 := by
      linarith only [V,mul_nonneg (add_nonneg hB hC) hv.le,mul_nonpos_of_nonneg_of_nonpos hm d0]
    have a0 : 0 ≤ ua := by linarith only [U,bz,cz,d0]
    have hu : 0 < ua+ud := by linarith only [U,bz,cz]
    dsimp only [P] at bad
    linarith only [mul_pos hH hu,aup a0 v0,dd,
      mul_nonpos_of_nonneg_of_nonpos hZ (show va - m*ud ≤ 0 by
        linarith only [V,mul_nonneg (add_nonneg hB hC) hv.le]),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn ha)
        (show A*x+jd ≤ 0 by linarith only [bad,mul_nonneg hC hx.le])]
  have prev : P+d*B*v ≤ e*ub := by
    dsimp only [P]
    linarith only [r0,mul_nonpos_of_nonneg_of_nonpos hd V,mul_nonneg he U.le]
  have lower : (H+n*a*e)*P ≤ e*Z*(B*v) := by
    linarith only [mul_le_mul_of_nonneg_left prev hE.le,mul_le_mul_of_nonneg_left bb he,
      mul_nonneg (mul_nonneg hH.le hd) (mul_nonneg hB hv.le)]
  have strict : n*a*P < Z*(B*v) := by
    by_contra! bad
    linarith only [lower,mul_le_mul_of_nonneg_left bad he,mul_pos hH pos]
  have bv : B*v ≤ 0 := by
    by_contra! bad
    linarith only [upper,mul_le_mul_of_nonneg_left strict.le hm,mul_pos hH bad]
  exact strict.not_ge ((mul_nonpos_of_nonneg_of_nonpos hZ bv).trans
    (mul_nonneg (mul_nonneg hn ha) pos.le))

open Lean Elab Command in
run_cmd do
  for decl in #[``finish] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioSigned
