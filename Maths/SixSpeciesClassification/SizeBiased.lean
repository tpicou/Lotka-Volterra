import Maths.SixSpeciesClassification.Covariance
import Mathlib.Tactic.Ring

/-! Second moments of unit-mean abundance coordinates on a finite mixture. -/
namespace Maths.SixSpeciesClassification.SizeBiased

open Maths.SixSpeciesClassification.Covariance

noncomputable section
variable {K I : Type*} [Fintype K] [Fintype I]

/-- Dividing an abundance column by its positive mean gives unit mean. -/
theorem normalized_mean (w f : K → ℝ) (hp : 0 < mean w f) :
    mean w (fun s => f s / mean w f) = 1 := by
  simp only [mean, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt hp)

def second (w f g : K → ℝ) : ℝ := mean w (fun s => f s * g s)

theorem second_symm (w f g : K → ℝ) : second w f g = second w g f := by
  simp only [second, mul_comm (f _) (g _)]

/-- The weights w_s f_s add to one when f has unit mean.
Their barycenter in any coordinate is exactly the corresponding second moment. -/
theorem biased_basis (w f g : K → ℝ) (hf : mean w f = 1) :
    (∑ s, w s * f s) = 1 ∧ mean (fun s => w s * f s) g = second w f g := by
  exact ⟨hf, by simp only [mean, second, mul_assoc]⟩

/-- Resident complementarity makes the intrinsic plus interaction sum at this
size-biased barycenter zero, even if the species is absent at some nodes. -/
theorem resident_balance (w f : K → ℝ) (x : I → K → ℝ) (a : I → ℝ) (r : ℝ)
    (hf : mean w f = 1) (hz : ∀ s, f s * (r + ∑ j, a j * x j s) = 0) :
    r + ∑ j, a j * second w f (x j) = 0 := by
  let v := fun s => w s * f s
  have H := mean_affine v x a r hf
  have M (j : I) : mean v (x j) = second w f (x j) := (biased_basis w f (x j) hf).2
  simp_rw [M] at H
  rw [← H]
  simp only [mean, v, mul_assoc, hz, mul_zero, Finset.sum_const_zero]

/-- Jensen's inequality for the square of any real projection. -/
theorem second_lower (w f : K → ℝ) (hp : ∀ s, 0 ≤ w s) (hn : ∑ s, w s = 1) :
    (mean w f)^2 ≤ second w f f := by
  have h : 0 ≤ ∑ s, w s * (f s - mean w f)^2 :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (hp s) (sq_nonneg _))
  have E (s : K) : w s * (f s - mean w f)^2 =
      w s * (f s * f s) - (w s * f s) * (2 * mean w f) + w s * (mean w f)^2 := by ring
  simp_rw [E] at h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hn,
    one_mul] at h
  change 0 ≤ second w f f - mean w f * (2 * mean w f) + (mean w f)^2 at h
  linarith [h]

/-- A nonnegative set of masses can include zeroes. Exactly its positive-mass
nodes straddle a nonconstant barycentric observation. -/
theorem supported_straddles (v f : K → ℝ) (hp : ∀ s, 0 ≤ v s) (hn : ∑ s, v s = 1) :
    (∃ s, 0 < v s ∧ mean v f < f s) ↔ ∃ s, 0 < v s ∧ f s < mean v f := by
  have balance : (∑ s, v s * (f s - mean v f)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hn, one_mul]
    exact sub_self _
  constructor
  · rintro ⟨s, hs, hf⟩
    by_contra! H
    have alln (t : K) : 0 ≤ v t * (f t - mean v f) := by
      rcases (hp t).eq_or_lt with h | h
      · simp [← h]
      · exact mul_nonneg h.le (sub_nonneg.mpr (H t h))
    have hpos := Finset.sum_pos' (fun t (_ : t ∈ Finset.univ) => alln t)
      ⟨s, Finset.mem_univ _, mul_pos hs (sub_pos.mpr hf)⟩
    linarith
  · rintro ⟨s, hs, hf⟩
    by_contra! H
    have alln (t : K) : v t * (f t - mean v f) ≤ 0 := by
      rcases (hp t).eq_or_lt with h | h
      · simp [← h]
      · exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (H t h))
    have hneg := Finset.sum_neg' (fun t (_ : t ∈ Finset.univ) => alln t)
      ⟨s, Finset.mem_univ _, mul_neg_of_pos_of_neg hs (sub_neg.mpr hf)⟩
    linarith

/-- A strict covariance requires a centered observation of its sign at a
support where the size-biasing species is actually resident. -/
theorem covariance_witness (w f g : K → ℝ) (hp : ∀ s, 0 ≤ w s) (hf : ∀ s, 0 ≤ f s)
    (a : ℝ) (hc : 0 < a * cov w f g) :
    ∃ s, 0 < w s ∧ 0 < f s ∧ 0 < a * (g s - mean w g) := by
  have ident : (∑ s, (w s * f s) * (a * (g s - mean w g))) = a * cov w f g := by
    have expand (s : K) : (w s * f s) * (a * (g s - mean w g)) =
        a * (w s * (f s * g s)) - (a * (w s * f s)) * mean w g := by ring
    simp_rw [expand]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [cov, mean]
    ring
  by_contra! no
  have nonpos (s : K) : (w s * f s) * (a * (g s - mean w g)) ≤ 0 := by
    rcases (hp s).eq_or_lt with h | h
    · simp [← h]
    rcases (hf s).eq_or_lt with k | k
    · simp [← k]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.le k.le) (no s h k)
  have B := Finset.sum_nonpos (s := Finset.univ) (fun s _ => nonpos s)
  rw [ident] at B
  exact (not_lt_of_ge B) hc

private theorem positive_required {loss p x y : ℝ} (hl : 0 < loss) (hp : 0 < p)
    (hy : y ≤ 0) (h : 0 ≤ -loss + y + p*x) : 0 < x := by
  by_contra! hx
  linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hx]

/-- The forced covariance orientations in the four-community worked example.
Each loss is the magnitude of the diagonal entry times a strictly positive
variance. The remaining positive magnitudes are the indicated interactions. -/
theorem worked_covariance {c05 c25 c23 c34 c14 c15 : ℝ}
    (loss : Fin 6 → ℝ) (hl : ∀ i, 0 < loss i)
    {p05 p50 p52 p23 p25 p32 p34 p41 p43 p14 p15 : ℝ}
    (hp05 : 0 < p05) (hp50 : 0 < p50) (hp52 : 0 < p52) (hp23 : 0 < p23)
    (hp25 : 0 < p25) (hp32 : 0 < p32) (hp34 : 0 < p34) (hp41 : 0 < p41)
    (hp43 : 0 < p43) (hp14 : 0 < p14) (hp15 : 0 < p15)
    (r0 : 0 ≤ -loss 0 - p05*c05) (r5 : 0 ≤ -loss 5 + p50*c05 + p52*c25)
    (r2 : 0 ≤ -loss 2 - p25*c25 + p23*c23) (r3 : 0 ≤ -loss 3 - p32*c23 + p34*c34)
    (r4 : 0 ≤ -loss 4 - p43*c34 - p41*c14) (r1 : 0 ≤ -loss 1 + p14*c14 + p15*c15) :
    0 < c15 := by
  have hn05 : 0 < -c05 := positive_required (hl 0) hp05 (le_refl 0) (by linarith)
  have h25 : 0 < c25 := positive_required (hl 5) hp52
    (mul_nonpos_of_nonneg_of_nonpos hp50.le (by linarith)) r5
  have h23 : 0 < c23 := positive_required (hl 2) hp23
    (neg_nonpos.mpr (mul_nonneg hp25.le h25.le)) (by linarith)
  have h34 : 0 < c34 := positive_required (hl 3) hp34
    (neg_nonpos.mpr (mul_nonneg hp32.le h23.le)) (by linarith)
  have hn14 : 0 < -c14 := positive_required (hl 4) hp41
    (neg_nonpos.mpr (mul_nonneg hp43.le h34.le)) (by linarith)
  exact positive_required (hl 1) hp15 (mul_nonpos_of_nonneg_of_nonpos hp14.le (by linarith)) r1

/-- At the unique community containing both species 1 and 5, positive
covariance makes species 5 exceed its ordinary mean. The resident balance
in rows 0 and 5 then gives a contradiction. Here x,f,g stand for species
0,1,5, and absent is the positive mean of species 2 times its input to row 5. -/
theorem worked_resident_contradiction (w x f g : K → ℝ) (t : K)
    (hw : ∀ s, 0 ≤ w s) (hf : ∀ s, 0 ≤ f s) (hmean : 0 ≤ mean w g)
    (ht : ∀ s, 0 < f s → 0 < g s → s = t) (hc : 0 < cov w f g)
    {d0 d5 a05 a50 absent : ℝ} (hd0 : 0 < d0) (hd5 : 0 < d5)
    (ha05 : 0 < a05) (ha50 : 0 < a50) (hm : 0 < absent)
    (r0 : 0 ≤ -d0*(x t - mean w x) - a05*(g t - mean w g))
    (r5 : 0 ≤ a50*(x t - mean w x) - d5*(g t - mean w g) - absent) :
    False := by
  have pos : 0 < (1 : ℝ) * cov w f g := by simpa using hc
  obtain ⟨s, _, hfs, hgs⟩ := covariance_witness w f g hw hf 1 pos
  have hg : 0 < g s - mean w g := by simpa using hgs
  have hs := ht s hfs (by linarith)
  subst s
  have hx : 0 < x t - mean w x :=
    positive_required hm ha50 (neg_nonpos.mpr (mul_nonneg hd5.le hg.le)) (by linarith)
  linarith [mul_pos hd0 hx, mul_pos ha05 hg]

end
end Maths.SixSpeciesClassification.SizeBiased
