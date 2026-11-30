import Maths.SixSpeciesClassification.FiveSupportMixture
import Maths.SixSpeciesClassification.FiveSupportSlope

/-! The H03/H11 local exclusion. The physical assumptions are the sign
pattern, the five selected positive resident points, and their growth guards. -/
namespace Maths.SixSpeciesClassification.FiveSupportTransport
open Face
noncomputable section

private theorem resident49_margin (p : Coeff) (y : Point) (hy : Resident p (residents f49) y)
    (hDA : 0 < 1+p.a*p.i+p.k*p.h) : 0 < (1+p.a*p.i+p.k*p.h)-p.a*(p.j+p.m+p.k*p.g) := by
  have r0 := hy.equation 0 (by decide)
  have r4 := hy.equation 4 (by decide)
  have r5 := hy.equation 5 (by decide)
  have a1 := hy.absent 1 (by decide)
  have a2 := hy.absent 2 (by decide)
  have a3 := hy.absent 3 (by decide)
  have pop := hy.present 0 (by decide)
  simp [rate,a1,a2,a3] at r0 r4 r5
  calc
    0 < (1+p.a*p.i+p.k*p.h)*(1+y 0) := mul_pos hDA (by linarith)
    _ = _ := by
      linear_combination -(1+p.a*p.i+p.k*p.h)*r0+p.a*(p.i*r0-p.k*r4-r5)

/-- On 12, 28, 41, 49 and 50, every strictly positive weighting gives positive
mean growth in at least one of rows 0, 2, 3, 4, 5. Either optional positive
input may be present. The two extra losses may both be strictly positive. -/
theorem five_support_exclusion (p : Coeff) (hp : Signs p) (branch : p.l = 0 ∨ p.m = 0)
    (y : Face → Point) (hy : ∀ F, Resident p (residents F) (y F)) (hg : Guards p y)
    (w : Face → ℝ) (hw : ∀ F, 0 < w F) :
    ∃ i : Fin 6, i ≠ 1 ∧ 0 < mean w (fun F => rate p (y F) i) := by
  by_contra! sat
  obtain ⟨ha,hK,hF,hU,hz,gap⟩ := physical_gap p hp y hy hg w hw sat
  let S := chart (effective p f12)
  let Q := chart (effective p f41)
  let b := (shear p).b
  let f := p.f+p.a*p.s
  let j₀ := p.j+p.m
  let I := p.i-j₀
  let P := 1+p.a*p.i
  let A := p.c*P+p.a*p.j*p.l
  let Z := p.h*(p.j+p.c*(p.k+p.m))+(1-p.g)*A
  have ⟨hb,_⟩ := shear_positive p _ (hy f49) hp.a hp.b hp.g hp.h hp.i hp.j hp.k hp.m hp.n hg.low49
  have hb' : 0 < b := hb
  have hf : 0 < f := add_pos_of_pos_of_nonneg hp.f (mul_nonneg hp.a.le hp.s)
  obtain ⟨hm,threshold⟩ := coefficient_threshold p hp y hy hg
  change 0 < Q.M at hm
  have ht : Q.DA ≤ b*Q.M := (div_le_iff₀ hm).mp threshold
  obtain ⟨den,table⟩ := physical_table p hp y hy hg
  have hG : 0 < Q.G := by
    have E := table f41 2 (by decide)
    change faceDen p f41*rate p (y f41) 2 = Q.G+0 at E
    linarith only [E,mul_pos (den f41) hg.high41]
  have hI : 0 < I := by
    by_contra! hn
    have coef := add_pos (mul_pos hp.e hp.h) (mul_pos hf
      (add_pos zero_lt_one (mul_pos hb' hp.g)))
    change (1+p.d)*faceDen p f50-(p.e*p.h+f*(1+b*p.g))*(p.i-p.j-p.m) < 0 at hK
    have diff : p.i-p.j-p.m = I := by dsimp [I,j₀]; ring
    rw [diff] at hK
    linarith only [hK,mul_nonpos_of_nonneg_of_nonpos coef.le hn,
      mul_pos (add_pos zero_lt_one hp.d) (den f50)]
  have hR := resident49_margin p _ (hy f49) (den f49)
  let u := -rate p (y f12) 5
  let v := 1+y f12 2
  let t := 1+y f12 3
  obtain ⟨hv,ht',source,_,slack,us⟩ := source_coordinates p _ (hy f12)
  change p.l = 1+p.c*(t-1)-v at source
  change p.k = 1+p.i+p.j*(t-1)+p.m*(v-1)+u at slack
  change S.U = -S.T*u at us
  have hT : 0 < S.T := den f12
  have hu : 0 < u := by
    by_contra! hn
    exact (us.symm.trans_lt hU).not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hT.le) hn)
  have hjc := add_pos_of_pos_of_nonneg hp.j (mul_nonneg hp.c.le hp.m)
  have hL : 0 < S.L := add_pos (mul_pos hp.k hT) (mul_pos hjc hp.e)
  have hV : S.L*(p.h-p.g) < S.V := by
    have ku : 0 < p.k-u := by
      have eqn : p.k-u = 1+I+p.j*t+p.m*v := by dsimp [I,j₀]; linear_combination slack
      rw [eqn]
      exact add_pos_of_pos_of_nonneg (add_pos (add_pos zero_lt_one hI) (mul_pos hp.j ht'))
        (mul_nonneg hp.m hv.le)
    have eqn : S.V-S.L*(p.h-p.g) = S.T*(p.k-u)+(p.j+p.c*p.m)*p.e := by
      change S.U+S.L*(1-p.g+p.h)-S.L*(p.h-p.g) = _
      change S.U+(p.k*S.T+(p.j+p.c*p.m)*p.e)*(1-p.g+p.h)-
        (p.k*S.T+(p.j+p.c*p.m)*p.e)*(p.h-p.g) = _
      rw [us]; ring
    linarith only [eqn,add_pos (mul_pos hT ku) (mul_pos hjc hp.e)]
  have hj₀ := add_pos_of_pos_of_nonneg hp.j hp.m
  have hag : 0 < p.h-p.a*p.g := by
    have eqn : j₀*(p.h-p.a*p.g) = Q.M+p.g*(1+p.a*I) := by
      change j₀*(p.h-p.a*p.g) = (p.h*j₀-p.g*P)+p.g*(1+p.a*I)
      dsimp [P,I]; ring
    by_contra! hn
    linarith only [eqn,add_pos hm (mul_pos hp.g (add_pos zero_lt_one (mul_pos hp.a hI))),
      mul_nonpos_of_nonneg_of_nonpos hj₀.le hn]
  have hZM : 0 < Z-p.c*Q.M := by
    have src : p.j+p.c*(p.k-p.j)-p.j*p.l =
        p.c*(1+I+u)+(p.j+p.c*p.m)*v := by
      dsimp [I,j₀]
      linear_combination p.c*slack-p.j*source
    have eqn : Z-p.c*Q.M = p.h*(p.j+p.c*(p.k-p.j)-p.j*p.l)+p.j*p.l*(p.h-p.a*p.g)+A := by
      change Z-p.c*(p.h*j₀-p.g*P) = _
      dsimp [Z,A,j₀]; ring
    rw [eqn,src]
    have hA : 0 < A := add_pos_of_pos_of_nonneg
      (mul_pos hp.c (add_pos zero_lt_one (mul_pos hp.a hp.i))) (mul_nonneg (mul_pos hp.a hp.j).le hp.l)
    exact add_pos (add_pos_of_pos_of_nonneg
      (mul_pos hp.h (add_pos (mul_pos hp.c (add_pos (add_pos zero_lt_one hI) hu)) (mul_pos hjc hv)))
      (mul_nonneg (mul_nonneg hp.j.le hp.l) hag.le)) hA
  have zpos : 0 < p.c-1+p.l := by
    by_contra! hn
    exact hz.not_ge (mul_nonpos_of_nonpos_of_nonneg hn (den f50).le)
  have pos := terminal_gap_positive p.a b p.c p.d p.e f p.g p.h p.i p.j p.k p.l p.m S.L S.V
    ha hb' hp.c hp.d hp.e hf hp.g hp.h hp.i hp.j hp.k hp.l hp.m (mul_eq_zero.mpr branch) hL
    hI hm hR ht hG hF zpos hV hZM
  change 0 < Q.G*Q.H*(Q.DB+p.a*I*(1+b*p.g))*S.V+
    (p.a-1)*S.L*Q.F*(Q.loss50*Q.H-max Q.loss49 0*
    ((1+p.d)*Q.DB-(p.e*p.h+f*(1+b*p.g))*I)) at pos
  have diff : p.i-p.j-p.m = I := by dsimp [I,j₀]; ring
  change Q.G*Q.H*(Q.DB+p.a*(p.i-p.j-p.m)*(1+b*p.g))*S.V+
    (p.a-1)*S.L*Q.F*(Q.loss50*Q.H-max Q.loss49 0*
    ((1+p.d)*Q.DB-(p.e*p.h+f*(1+b*p.g))*(p.i-p.j-p.m))) ≤ 0 at gap
  rw [diff] at gap
  exact pos.not_ge gap

/-- The same conclusion when the source is the physical equilibrium on 14. -/
theorem five_support_exclusion_source14 (p : Coeff) (hp : Signs p) (branch : p.l = 0 ∨ p.m = 0)
    (y : Face → Point) (source : Resident p {1,2,3} (y f12))
    (hy : ∀ F, F ≠ f12 → Resident p (residents F) (y F)) (hg : Guards p y)
    (w : Face → ℝ) (hw : ∀ F, 0 < w F) :
    ∃ i : Fin 6, i ≠ 1 ∧ 0 < mean w (fun F => rate p (y F) i) := by
  let z := Function.update y f12 (Function.update (y f12) 1 (-1))
  obtain ⟨h12,lower⟩ := drop_source p _ hp.g.le source
  have hres (F : Face) : Resident p (residents F) (z F) := by
    by_cases e : F = f12
    · subst F; simpa [z] using h12
    · simpa [z,e] using hy F e
  have guards : Guards p z := ⟨hg.high50,hg.high41,hg.high49,hg.high28,hg.low49⟩
  obtain ⟨i,hi,h⟩ := five_support_exclusion p hp branch z hres guards w hw
  refine ⟨i,hi,lt_of_lt_of_le h ?_⟩
  unfold mean
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (lower i hi) (hw f12).le) le_rfl) le_rfl) le_rfl) le_rfl

end
end Maths.SixSpeciesClassification.FiveSupportTransport
