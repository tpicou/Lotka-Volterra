import Maths.SixSpeciesClassification.FiveSupportFaces
import Maths.SixSpeciesClassification.FiveSupportGaps
import Maths.SixSpeciesClassification.FiveSupportMargins

/-! From the physical five-support hypotheses to the necessary weight gaps.
Source quantities use f+s and terminal quantities use f+a*s. -/
namespace Maths.SixSpeciesClassification.FiveSupportTransport
open Face
noncomputable section

structure Signs (p : Coeff) : Prop where
  a : 0 < p.a
  b : 0 < p.b
  c : 0 < p.c
  d : 0 < p.d
  e : 0 < p.e
  f : 0 < p.f
  g : 0 < p.g
  h : 0 < p.h
  i : 0 < p.i
  j : 0 < p.j
  k : 0 < p.k
  l : 0 ≤ p.l
  m : 0 ≤ p.m
  n : 0 ≤ p.n
  s : 0 ≤ p.s

structure Guards (p : Coeff) (y : Face → Point) : Prop where
  high50 : 0 < rate p (y f50) 0
  high41 : 0 < rate p (y f41) 2
  high49 : 0 < rate p (y f49) 3
  high28 : 0 < rate p (y f28) 5
  low49 : rate p (y f49) 1 ≤ 0

def mean (w v : Face → ℝ) : ℝ :=
  w f12*v f12 + w f28*v f28 + w f41*v f41 + w f49*v f49 + w f50*v f50

private theorem mean_mono {w f g : Face → ℝ} (hw : ∀ F, 0 < w F)
    (h : ∀ F, f F ≤ g F) : mean w f ≤ mean w g := by
  have H (F) := mul_le_mul_of_nonneg_left (h F) (hw F).le
  unfold mean
  linarith only [H f12,H f28,H f41,H f49,H f50]

def faceDen (p : Coeff) (F : Face) : ℝ := denominator (chart (effective p F)) F
def faceNum (p : Coeff) (F : Face) : Point := numerator (effective p F) (chart (effective p F)) F

/-- Under the physical guards, the determinant-scaled growth is exact on
every used row, up to the displayed nonnegative correction on 50. -/
theorem physical_table (p : Coeff) (hp : Signs p) (y : Face → Point)
    (hy : ∀ F, Resident p (residents F) (y F)) (hg : Guards p y) :
    (∀ F, 0 < faceDen p F) ∧ ∀ F i, i ≠ 1 →
      faceDen p F * rate p (y F) i = faceNum p F i +
        (if F = f50 ∧ i = 3 then faceDen p F*p.s*rate p (y F) 0 else 0) := by
  have ⟨hb,_⟩ := shear_positive p _ (hy f49) hp.a hp.b hp.g hp.h hp.i hp.j hp.k hp.m hp.n hg.low49
  have hd := add_pos_of_pos_of_nonneg hp.h (mul_nonneg hp.n hp.g.le)
  constructor
  · intro F
    have ha := hp.a
    have hc := hp.c
    have hδ := hp.d
    have hi := hp.i
    have hk := hp.k
    have hh := hp.h
    have hj := hp.j
    have hf := hp.f
    have hs := hp.s
    have hg' := hp.g
    cases F
    all_goals first
      | change 0 < 1+p.c*p.d; positivity
      | change 0 < 1+p.a*p.i+p.j*(p.f+p.a*p.s); positivity
      | change 0 < 1+p.a*p.i+p.k*p.h; positivity
      | change 0 < 1+(shear p).b*p.g+p.k*p.h; positivity
  · intro F i hi
    obtain ⟨resident,rows⟩ := effective_rows p F _ (hy F) hd
    have eqn := physical_chart _ F _ resident rfl rfl i
    rw [rows _ hi,mul_add]
    change faceDen p F * rate (effective p F) (y F) i = faceNum p F i at eqn
    rw [eqn]
    split <;> ring

/-- The physical selection forces a nonpositive gap for either positive-input
chart. The maximum uses the upper weight bound at 49 exactly when its
loss coefficient is nonnegative. The four forced strict signs are included. -/
theorem physical_gap (p : Coeff) (hp : Signs p) (y : Face → Point)
    (hy : ∀ F, Resident p (residents F) (y F)) (hg : Guards p y)
    (w : Face → ℝ) (hw : ∀ F, 0 < w F)
    (sat : ∀ i : Fin 6, i ≠ 1 → mean w (fun F => rate p (y F) i) ≤ 0) :
    let S := chart (effective p f12)
    let Q := chart (effective p f41)
    1 < p.a ∧ Q.K < 0 ∧ Q.F < 0 ∧ S.U < 0 ∧ 0 < Q.loss50 ∧
    Q.G*Q.H*Q.J*S.V+(p.a-1)*S.L*Q.F*(Q.loss50*Q.H-max Q.loss49 0*Q.K) ≤ 0 := by
  let S := chart (effective p f12)
  let Q := chart (effective p f41)
  obtain ⟨hden,eqn⟩ := physical_table p hp y hy hg
  have pos (F i) (hi : i ≠ 1) (hfi : ¬(F = f50 ∧ i = 3)) (H : 0 < rate p (y F) i) :
      0 < faceNum p F i := by
    have E := eqn F i hi
    simp only [hfi, ite_false, add_zero] at E
    exact E ▸ mul_pos (hden F) H
  have hJ : 0 < Q.J := pos f50 0 (by decide) (by decide) hg.high50
  have hH : 0 < Q.H := pos f49 3 (by decide) (by decide) hg.high49
  have hG : 0 < Q.G := pos f41 2 (by decide) (by decide) hg.high41
  have hV : 0 < S.V := pos f28 5 (by decide) (by decide) hg.high28
  let v := fun F => w F / faceDen p F
  have hv (F) : 0 < v F := div_pos (hw F) (hden F)
  have relaxed (i : Fin 6) (hi : i ≠ 1) : mean v (fun F => faceNum p F i) ≤ 0 := by
    have term (F) : faceNum p F i / faceDen p F ≤ rate p (y F) i := by
      apply (div_le_iff₀ (hden F)).mpr
      have E := eqn F i hi
      split at E
      · rename_i H
        rw [H.1] at *
        linarith only [E,mul_nonneg (mul_nonneg (hden f50).le hp.s) hg.high50.le]
      · linarith only [E]
    calc
      _ = mean w (fun F => faceNum p F i / faceDen p F) := by unfold mean v; ring
      _ ≤ _ := (mean_mono hw term).trans (sat i hi)
  have r0 := relaxed 0 (by decide)
  have r2 := relaxed 2 (by decide)
  have r3 := relaxed 3 (by decide)
  have r4 := relaxed 4 (by decide)
  have r5 := relaxed 5 (by decide)
  change v f12*((1-p.a)*S.T)+v f28*((1-p.a)*S.T)+v f41*0+v f49*0+v f50*Q.J ≤ 0 at r0
  change v f12*0+v f28*0+v f41*Q.G+v f49*(-Q.loss49)+v f50*(-Q.loss50) ≤ 0 at r2
  change v f12*0+v f28*0+v f41*0+v f49*Q.H+v f50*Q.K ≤ 0 at r3
  change v f12*(S.r*S.T)+v f28*0+v f41*Q.F+v f49*0+v f50*0 ≤ 0 at r4
  change v f12*S.U+v f28*S.V+v f41*0+v f49*0+v f50*0 ≤ 0 at r5
  have hr : 0 < S.r := by
    have E := (hy f28).equation 4 (by decide)
    have H := (hy f28).present 4 (by decide)
    have h1 := (hy f28).absent 1 (by decide)
    have h5 := (hy f28).absent 5 (by decide)
    simp [rate,h1,h5] at E
    change 0 < 1-p.g+p.h
    linarith
  have zero : Q.J*v f50 ≤ (p.a-1)*S.T*(v f12+v f28) := by linarith only [r0]
  have three : Q.H*v f49+Q.K*v f50 ≤ 0 := by linarith only [r3]
  have four : S.T*S.r*v f12+Q.F*v f41 ≤ 0 := by linarith only [r4]
  have five : S.U*v f12+S.V*v f28 ≤ 0 := by linarith only [r5]
  obtain ⟨ha,hK,hF,hU⟩ := forced_signs (hden f12) hJ hH hr hV
    (hv f12) (hv f28) (hv f41) (hv f49) (hv f50) zero three four five
  have hZ : 0 < Q.loss50 := by
    by_contra! hn
    have z : p.c-1+p.l ≤ 0 := by
      by_contra! hz
      exact (mul_pos hz (hden f50)).not_ge hn
    have e := eqn f49 2 (by decide)
    change faceDen p f49*rate p (y f49) 2 = -Q.loss49+0 at e
    have a2 := (hy f49).absent 2 (by decide)
    have a3 := (hy f49).absent 3 (by decide)
    have hi := (hy f49).present 0 (by decide)
    have hrate : 0 ≤ rate p (y f49) 2 := by
      simp [rate,a2,a3]
      linarith [mul_nonneg hp.l (show 0 ≤ y f49 0+1 by linarith)]
    have h49 : Q.loss49 ≤ 0 := by linarith only [e,mul_nonneg (hden f49).le hrate]
    linarith only [r2,mul_pos (hv f41) hG,
      mul_nonneg (hv f49).le (neg_nonneg.mpr h49), mul_nonneg (hv f50).le (neg_nonneg.mpr hn)]
  refine ⟨by linarith,hK,hF,hU,hZ,?_⟩
  apply necessary_gap (hT := hden f12) hJ hG hH hr hV ha.le hK.le hF.le
    (le_max_right _ _) hZ.le (hv f12) (show S.V-S.U = S.L*S.r by
      change (S.U+S.L*S.r)-S.U = _; ring) zero _ three four five
  linarith only [r2, mul_le_mul_of_nonneg_right (le_max_left Q.loss49 0) (hv f49).le]

/-- Both source formulas follow at the actual source point. The slack uses
the effective source growth even when the terminal coefficient differs. -/
theorem source_coordinates (p : Coeff) (y : Point) (hy : Resident p (residents f12) y) :
    let S := chart (effective p f12)
    let v := 1+y 2
    let t := 1+y 3
    let u := -rate p y 5
    0 < v ∧ 0 < t ∧ p.l = 1+p.c*(t-1)-v ∧
    p.f+p.s = p.e+t-1+p.d*(v-1) ∧
    p.k = 1+p.i+p.j*(t-1)+p.m*(v-1)+u ∧ S.U = -S.T*u := by
  have h0 := hy.absent 0 (by decide)
  have h1 := hy.absent 1 (by decide)
  have h4 := hy.absent 4 (by decide)
  have h5 := hy.absent 5 (by decide)
  have h2 := hy.equation 2 (by decide)
  have h3 := hy.equation 3 (by decide)
  have p2 := hy.present 2 (by decide)
  have p3 := hy.present 3 (by decide)
  simp [rate,h0,h4,h5] at h2 h3
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · simp [rate,h0,h4,h5]; ring
  · simp [chart,effective,shear,rate,h0,h4,h5]
    linear_combination (p.m-p.j*p.d)*h2 + (p.j+p.c*p.m)*h3

/-- The terminal guard at 49 gives the lower coefficient threshold on the
sheared row, in exactly the denominator used by the two slope proofs. -/
theorem coefficient_threshold (p : Coeff) (hp : Signs p) (y : Face → Point)
    (hy : ∀ F, Resident p (residents F) (y F)) (hg : Guards p y) :
    let Q := chart (effective p f49)
    0 < Q.M ∧ Q.DA/Q.M ≤ (shear p).b := by
  have hd := add_pos_of_pos_of_nonneg hp.h (mul_nonneg hp.n hp.g.le)
  obtain ⟨hb,low⟩ := shear_positive p _ (hy f49) hp.a hp.b hp.g hp.h hp.i hp.j hp.k hp.m hp.n hg.low49
  have resident := (effective_rows p f49 _ (hy f49) hd).1
  have eqn := physical_chart _ _ _ resident rfl rfl 1
  let Q := chart (effective p f49)
  change Q.DA*rate (shear p) (y f49) 1 = Q.DA-(shear p).b*Q.M at eqn
  have hDA : 0 < Q.DA := (physical_table p hp y hy hg).1 f49
  have bound : Q.DA ≤ (shear p).b*Q.M := by
    linarith only [eqn,mul_nonpos_of_nonneg_of_nonpos hDA.le low]
  have hm : 0 < Q.M := by
    by_contra! hn
    linarith only [bound,hDA,mul_nonpos_of_nonneg_of_nonpos hb.le hn]
  exact ⟨hm,(div_le_iff₀ hm).mpr bound⟩

/-- In the row-5-input branch the positive source population and slack
give the two strict source comparisons used by the terminal inequalities. -/
theorem row_five_source (p : Coeff) (hp : Signs p) (y : Point)
    (hy : Resident p (residents f12) y) (hl : p.l = 0)
    (hI : 0 < p.i-(p.j+p.m)) (hU : (chart (effective p f12)).U < 0) :
    let S := chart (effective p f12)
    0 < p.c*(p.k-p.j)+p.j ∧ S.L*(p.h-p.g) < S.V := by
  obtain ⟨hv,_,source,_,slack,us⟩ := source_coordinates p y hy
  let S := chart (effective p f12)
  have hT : 0 < S.T := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp.c.le hp.d.le)
  have hu : 0 < -rate p y 5 := by
    by_contra! hn
    exact (us.symm.trans_lt hU).not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hT.le) hn)
  have B : p.c*(p.k-p.j)+p.j = p.c*(1+(p.i-(p.j+p.m))+(-rate p y 5))+
      (p.j+p.c*p.m)*(1+y 2) := by
    rw [hl] at source
    linear_combination p.c*slack - p.j*source
  have js := add_pos_of_pos_of_nonneg hp.j (mul_nonneg hp.c.le hp.m)
  constructor
  · rw [B]
    exact add_pos (mul_pos hp.c (by linarith)) (mul_pos js hv)
  · have iden : S.V-S.L*(p.h-p.g) = S.T*(1+p.i)+(p.j+p.c*p.m)*(p.f+p.s) := by
      simp [S,chart,effective,shear,hl]; ring
    have pos := add_pos (mul_pos hT (by linarith [hp.i] : 0 < 1+p.i))
      (mul_pos js (add_pos_of_pos_of_nonneg hp.f hp.s))
    linarith only [iden,pos]

/-- The row-2-input slope margins in the coordinates of the actual physical
points. The free quantities in the polynomial proof are obtained from
the positive populations on 12 and the negative growth of its row 5. -/
theorem physical_row_two_margins (p : Coeff) (hp : Signs p) (y : Face → Point)
    (hy : ∀ F, Resident p (residents F) (y F)) (hg : Guards p y)
    (hm : p.m = 0) (hK : (chart (effective p f41)).K < 0)
    (hU : (chart (effective p f12)).U < 0) :
    let Q := chart (effective p f41)
    let P := 1+p.a*p.i
    let A := p.c*P+p.a*p.j*p.l
    let Z := p.h*(p.j+p.c*p.k)+(1-p.g)*A
    0 < Z ∧ 0 < Z*Q.DA-p.c*p.k*Q.M*p.h ∧ 0 < Z*Q.W+p.c*p.k*Q.M*(1-p.g) ∧
      0 < p.j*Z*Q.DA+p.c*p.k*Q.M*(p.h*p.k+P*(1-p.g)) := by
  obtain ⟨hv,_,source,_,slack,us⟩ := source_coordinates p _ (hy f12)
  have S := (physical_table p hp y hy hg).1
  have hT := S f12
  have hu : 0 < -rate p (y f12) 5 := by
    by_contra! hn
    exact (us.symm.trans_lt hU).not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hT.le) hn)
  obtain ⟨hb,_⟩ := shear_positive p _ (hy f49) hp.a hp.b hp.g hp.h hp.i hp.j hp.k hp.m hp.n hg.low49
  have hh := hp.h
  have he := hp.e
  have hf := hp.f
  have ha := hp.a
  have hs := hp.s
  have hgg := hp.g
  have iGap : 0 < p.i-p.j := by
    by_contra! hn
    have E : 0 ≤ p.e*p.h+(p.f+p.a*p.s)*(1+(shear p).b*p.g) := by positivity
    change (1+p.d)*faceDen p f50-(p.e*p.h+(p.f+p.a*p.s)*(1+(shear p).b*p.g))*
      (p.i-p.j-p.m) < 0 at hK
    rw [hm,sub_zero] at hK
    linarith only [hK,mul_nonpos_of_nonneg_of_nonpos E hn,
      mul_pos (show 0 < 1+p.d by linarith [hp.d]) (S f50)]
  have hM := (coefficient_threshold p hp y hy hg).1
  change 0 < p.h*(p.j+p.m)-p.g*(1+p.a*p.i) at hM
  rw [hm,add_zero] at hM
  have kk : p.k = 1+(p.i-p.j)+p.j*(1+y f12 3)+(-rate p (y f12) 5) := by
    rw [hm,zero_mul,add_zero] at slack
    linarith
  have H := row_two_margins hp.a hp.c hp.g hp.h hp.j iGap hp.k hp.l hu hv source kk hM
  simpa [chart,effective,shear,hm] using H

end
end Maths.SixSpeciesClassification.FiveSupportTransport
