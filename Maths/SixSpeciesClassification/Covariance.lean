import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Finite covariance identities for mixtures of Lotka–Volterra support equilibria. -/
namespace Maths.SixSpeciesClassification.Covariance

noncomputable section
variable {K I : Type*} [Fintype K] [Fintype I]

def mean (w f : K → ℝ) : ℝ := ∑ s, w s * f s

def cov (w f g : K → ℝ) : ℝ := mean w (fun s => f s * g s) - mean w f * mean w g

private theorem mean_add (w f g : K → ℝ) :
    mean w (fun s => f s + g s) = mean w f + mean w g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_sub (w f g : K → ℝ) :
    mean w (fun s => f s - g s) = mean w f - mean w g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

private theorem mean_scale (w f : K → ℝ) (c : ℝ) :
    mean w (fun s => c * f s) = c * mean w f := by
  simp [mean, Finset.mul_sum, mul_left_comm]

private theorem mean_const (w : K → ℝ) (hw : ∑ s, w s = 1) (c : ℝ) :
    mean w (fun _ => c) = c := by
  simp [mean, ← Finset.sum_mul, hw]

theorem cov_symmetric (w f g : K → ℝ) : cov w f g = cov w g f := by
  simp [cov, mul_comm]

/-- The sign of a covariance can be bounded using only pairwise comparisons. -/
theorem pair_identity (w f g : K → ℝ) (hw : ∑ s, w s = 1) :
    mean w (fun s => mean w (fun t => (f s-f t)*(g s-g t))) = 2 * cov w f g := by
  have inner (s : K) : mean w (fun t => (f s-f t)*(g s-g t)) =
      f s*g s - f s*mean w g - g s*mean w f + mean w (fun t => f t*g t) := by
    calc
      _ = mean w (fun t => f s*g s - f s*g t - g s*f t + f t*g t) :=
        congrArg (mean w) (funext (fun t => by ring))
      _ = _ := by rw [mean_add, mean_sub, mean_sub, mean_const w hw, mean_scale, mean_scale]
  calc
    _ = mean w (fun s => f s*g s - mean w g*f s - mean w f*g s + mean w (fun t => f t*g t)) :=
      congrArg (mean w) (funext (fun s => by rw [inner]; ring))
    _ = _ := by rw [mean_add, mean_sub, mean_sub, mean_const w hw, mean_scale, mean_scale]; unfold cov; ring

/-- A strict variance follows whenever two positive-weight nodes differ. -/
theorem variance_pos (w f : K → ℝ) (hw : ∑ s, w s = 1) (hp : ∀ s, 0 < w s)
    (h : ∃ s t, f s ≠ f t) : 0 < cov w f f := by
  obtain ⟨s,t,ht⟩ := h
  have base (u v : K) : 0 ≤ w v * ((f u-f v)*(f u-f v)) := mul_nonneg (hp v).le (mul_self_nonneg _)
  have hn (u : K) : 0 ≤ mean w (fun v => (f u-f v)*(f u-f v)) :=
    Finset.sum_nonneg (fun v _ => base u v)
  have hpos : 0 < mean w (fun v => (f s-f v)*(f s-f v)) :=
    Finset.sum_pos' (fun v _ => base s v) ⟨t, Finset.mem_univ _, mul_pos (hp t) (mul_self_pos.mpr (sub_ne_zero.mpr ht))⟩
  have allpos : 0 < mean w (fun u => mean w (fun v => (f u-f v)*(f u-f v))) :=
    Finset.sum_pos' (fun u _ => mul_nonneg (hp u).le (hn u)) ⟨s,Finset.mem_univ _,mul_pos (hp s) hpos⟩
  rw [pair_identity w f f hw] at allpos
  linarith

/-- A positive interaction times a covariance term requires two nodes contributing
with the same strict sign after multiplication by that interaction. -/
theorem positive_pair (w f g : K → ℝ) (a : ℝ) (hw : ∑ s, w s = 1) (hp : ∀ s, 0 ≤ w s)
    (h : 0 < a * cov w f g) : ∃ s t, 0 < a * ((f s-f t)*(g s-g t)) := by
  by_contra! hn
  have inner (s : K) : mean w (fun t => a*((f s-f t)*(g s-g t))) ≤ 0 :=
    Finset.sum_nonpos (fun t _ => mul_nonpos_of_nonneg_of_nonpos (hp t) (hn s t))
  have total : mean w (fun s => a * mean w (fun t => (f s-f t)*(g s-g t))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro s _
    change w s * (a * mean w (fun t => (f s-f t)*(g s-g t))) ≤ 0
    rw [←mean_scale w (fun t => (f s-f t)*(g s-g t)) a]
    exact mul_nonpos_of_nonneg_of_nonpos (hp s) (inner s)
  rw [mean_scale, pair_identity w f g hw] at total
  nlinarith

private theorem mean_sum (w : K → ℝ) (f : I → K → ℝ) :
    mean w (fun s => ∑ j, f j s) = ∑ j, mean w (f j) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Resident complementarity converts the covariance sum into minus the product
of mean abundance and mean invasion. The intrinsic growth cancels exactly. -/
theorem growth_balance (w x : K → ℝ) (y : I → K → ℝ) (a : I → ℝ) (r : ℝ)
    (hw : ∑ s, w s = 1)
    (hz : ∀ s, x s * (r + ∑ j, a j * y j s) = 0) :
    (∑ j, a j * cov w x (y j)) = -mean w x * mean w (fun s => r + ∑ j, a j * y j s) := by
  have gr : mean w (fun s => r + ∑ j, a j*y j s) = r + ∑ j, a j*mean w (y j) := by
    rw [mean_add, mean_const w hw, mean_sum]
    simp_rw [mean_scale]
  have z : r * mean w x + ∑ j, a j * mean w (fun s => x s * y j s) = 0 := by
    calc
      _ = mean w (fun s => r*x s + ∑ j, a j*(x s*y j s)) := by
        rw [mean_add, mean_scale, mean_sum]; simp_rw [mean_scale]
      _ = mean w (fun _ => 0) := by
        apply congrArg (mean w); funext s
        convert hz s using 1
        simp [mul_add, Finset.mul_sum, mul_left_comm, mul_comm]
      _ = 0 := mean_const w hw 0
  rw [gr]
  simp only [cov, mul_sub, Finset.sum_sub_distrib]
  have fac : (∑ j, a j * (mean w x * mean w (y j))) = mean w x * ∑ j, a j*mean w (y j) := by
    rw [Finset.mul_sum]; simp_rw [mul_left_comm]
  rw [fac]
  linarith

/-- In a saturated mixture every species with strictly positive variance
requires a distinct species making a strictly positive covariance contribution. -/
theorem incoming (w : K → ℝ) (x : I → K → ℝ) (a : I → I → ℝ) (r : I → ℝ)
    (hw : ∑ s, w s = 1) (hp : ∀ s, 0 ≤ w s) (hx : ∀ i s, 0 ≤ x i s)
    (res : ∀ i s, x i s * (r i + ∑ j, a i j * x j s) = 0)
    (bad : ∀ i, mean w (fun s => r i + ∑ j, a i j * x j s) ≤ 0)
    (i : I) (self : a i i < 0) (var : 0 < cov w (x i) (x i)) :
    ∃ j, j ≠ i ∧ 0 < a i j * cov w (x i) (x j) := by
  by_contra! h
  have diag := mul_neg_of_neg_of_pos self var
  have hrow (j : I) : a i j * cov w (x i) (x j) ≤ 0 := by
    by_cases he : j = i
    · simpa [he] using diag.le
    · exact h j he
  have hneg := Finset.sum_neg' (s := Finset.univ) (fun j _ => hrow j) ⟨i,Finset.mem_univ _,diag⟩
  rw [growth_balance w (x i) x (a i) (r i) hw (res i)] at hneg
  have hn : 0 ≤ mean w (x i) := Finset.sum_nonneg (fun s _ => mul_nonneg (hp s) (hx i s))
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn) (bad i))) hneg


/-- The incoming positive contribution also forces the source species to vary,
so the incoming-arc test may be repeated after discarding constant species. -/
theorem source_varies (w f g : K → ℝ) (a : ℝ) (hw : ∑ s, w s = 1) (hp : ∀ s, 0 < w s)
    (h : 0 < a * cov w f g) : 0 < cov w g g := by
  obtain ⟨s,t,ht⟩ := positive_pair w f g a hw (fun u => (hp u).le) h
  apply variance_pos w g hw hp
  refine ⟨s,t,?_⟩
  intro he
  simp [he] at ht

/-- Opposite-signed reciprocal interactions cannot both have strictly positive
covariance contributions. -/
theorem reciprocal (w f g : K → ℝ) (a b : ℝ) (hab : a*b < 0)
    (ha : 0 < a * cov w f g) : b * cov w g f < 0 := by
  rw [cov_symmetric w g f]
  rcases mul_neg_iff.mp hab with hh | hh <;> rcases mul_pos_iff.mp ha with hy | hy
  · exact mul_neg_of_neg_of_pos hh.2 hy.2
  · linarith [hh.1, hy.1]
  · linarith [hh.1, hy.1]
  · exact mul_neg_of_pos_of_neg hh.2 hy.2

/-- The affine invasion value at the barycenter equals the mean invasion. -/
theorem mean_affine (w : K → ℝ) (x : I → K → ℝ) (a : I → ℝ) (r : ℝ)
    (hw : ∑ s, w s = 1) :
    mean w (fun s => r + ∑ j, a j*x j s) = r + ∑ j, a j*mean w (x j) := by
  rw [mean_add, mean_const w hw, mean_sum]
  simp_rw [mean_scale]

/-- A positive-weight mean lies strictly between the extreme values whenever
the sampled coordinate is nonconstant. -/
theorem mean_straddles (w f : K → ℝ) (hw : ∑ s, w s = 1) (hp : ∀ s, 0 < w s) :
    (∃ s, mean w f < f s) ↔ ∃ t, f t < mean w f := by
  have balance : mean w (fun s => f s - mean w f) = 0 := by rw [mean_sub, mean_const w hw, sub_self]
  constructor
  · rintro ⟨s,hs⟩
    by_contra! hn
    have hi : 0 < mean w (fun t => f t - mean w f) := Finset.sum_pos'
      (fun t _ => mul_nonneg (hp t).le (sub_nonneg.mpr (hn t)))
      ⟨s,Finset.mem_univ _,mul_pos (hp s) (sub_pos.mpr hs)⟩
    linarith
  · rintro ⟨t,ht⟩
    by_contra! hn
    have hi : mean w (fun s => f s - mean w f) < 0 := Finset.sum_neg'
      (fun s _ => mul_nonpos_of_nonneg_of_nonpos (hp s).le (sub_nonpos.mpr (hn s)))
      ⟨t,Finset.mem_univ _,mul_neg_of_pos_of_neg (hp t) (sub_neg.mpr ht)⟩
    linarith

/-- A positive covariance term must also be visible between one node and
the barycenter. This uses the same barycenter for every species. -/
theorem positive_centered (w f g : K → ℝ) (a : ℝ) (hw : ∑ s, w s = 1) (hp : ∀ s, 0 ≤ w s)
    (h : 0 < a * cov w f g) : ∃ s, 0 < a * ((f s-mean w f)*(g s-mean w g)) := by
  have cent : mean w (fun s => (f s-mean w f)*(g s-mean w g)) = cov w f g := by
    calc
      _ = mean w (fun s => f s*g s - mean w g*f s - mean w f*g s + mean w f*mean w g) :=
        congrArg (mean w) (funext (fun s => by ring))
      _ = _ := by rw [mean_add, mean_sub, mean_sub, mean_const w hw, mean_scale, mean_scale]; unfold cov; ring
  by_contra! hn
  have bad : mean w (fun s => a * ((f s-mean w f)*(g s-mean w g))) ≤ 0 :=
    Finset.sum_nonpos (fun s _ => mul_nonpos_of_nonneg_of_nonpos (hp s) (hn s))
  rw [mean_scale, cent] at bad
  linarith

end
end Maths.SixSpeciesClassification.Covariance
