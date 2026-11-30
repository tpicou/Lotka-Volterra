import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar endpoint arguments for the two rectangle exclusions. Matrix identities,
physical-face hypotheses, and finite case coverage are checked separately. -/
namespace Maths.SixSpeciesClassification.RectangleEndpoints

/-- A strictly positive affine expression at both endpoints is positive between
them. The lower endpoint may be attained. -/
theorem affine_positive_between (p q lo hi x : ℝ)
    (hinterval : lo < hi) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hleft : 0 < p * lo + q) (hright : 0 < p * hi + q) :
    0 < p * x + q := by
  have hwidth : 0 < hi - lo := sub_pos.mpr hinterval
  have hremaining : 0 ≤ hi - x := sub_nonneg.mpr hhi
  have hused : 0 ≤ x - lo := sub_nonneg.mpr hlo
  have hsum : 0 < (hi - x) * (p * lo + q) + (x - lo) * (p * hi + q) := by
    rcases eq_or_lt_of_le hlo with hx | hx
    · subst x
      simpa using mul_pos hwidth hleft
    · have ht : 0 < x - lo := sub_pos.mpr hx
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos ht hright)
  have hid : (hi - lo) * (p * x + q) =
      (hi - x) * (p * lo + q) + (x - lo) * (p * hi + q) := by ring
  have hscaled : 0 < (hi - lo) * (p * x + q) := by rw [hid]; exact hsum
  exact (mul_pos_iff_of_pos_left hwidth).mp hscaled

/-- Four strictly positive corner values suffice for a bilinear expression.
The closed square includes zero-rate endpoint fractions. -/
theorem bilinear_positive_square (a b c d x y : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h00 : 0 < d) (h10 : 0 < b + d) (h01 : 0 < c + d)
    (h11 : 0 < a + b + c + d) : 0 < a * x * y + b * x + c * y + d := by
  have hleft : 0 < c * y + d :=
    affine_positive_between c d 0 1 y (by norm_num) hy hy1
      (by simpa using h00) (by simpa using h01)
  have hright : 0 < (a + c) * y + (b + d) :=
    affine_positive_between (a + c) (b + d) 0 1 y (by norm_num) hy hy1
      (by simpa using h10) (by nlinarith only [h11])
  have h := affine_positive_between (a * y + b) (c * y + d) 0 1 x
    (by norm_num) hx hx1 (by simpa using hleft) (by nlinarith only [hright])
  nlinarith only [h]

/-- The physical fifth coordinate at the upper coefficient endpoint makes the
required loss strictly negative. This is the cleared identity; no denominator
or virtual resident point is silently assumed positive. -/
theorem upper_loss_negative (A ell c H t Q UA N loss gap : ℝ)
    (hA : 0 < A) (hell : 0 < ell) (hc : 0 < c) (hH : 0 < H)
    (ht : 0 < t) (hQ : 0 ≤ Q) (hAt : 0 ≤ A - t)
    (hUA : 0 < UA) (hN : 0 < N) (hgap : 0 < gap)
    (hid : A * ell * loss + A * c * N =
      -H * (c * (A * t * UA + Q * (A - t)) + A * t * ell * gap)) :
    loss < 0 := by
  have hinside : 0 < c * (A * t * UA + Q * (A - t)) + A * t * ell * gap := by
    positivity
  have hnegative : -H * (c * (A * t * UA + Q * (A - t)) + A * t * ell * gap) < 0 := by
    simpa only [neg_mul] using neg_neg_of_pos (mul_pos hH hinside)
  have hNpos : 0 < A * c * N := by positivity
  have hscaled : A * ell * loss < 0 := by linarith only [hid, hnegative, hNpos]
  by_contra hn
  have hnonneg : 0 ≤ A * ell * loss :=
    mul_nonneg (le_of_lt (mul_pos hA hell)) (le_of_not_gt hn)
  linarith only [hscaled, hnonneg]

/-- Cross multiplication transfers a strict gap without dividing by a signed
virtual loss. Only the two gain quantities are required positive. -/
theorem transfer_gap (P U G I Gv Iv : ℝ)
    (hU : 0 ≤ U) (hG : 0 < G) (hGv : 0 < Gv)
    (hgap : 0 < P * Gv - U * Iv) (hcompare : 0 ≤ G * Iv - Gv * I) :
    0 < P * G - U * I := by
  have hsum : 0 < G * (P * Gv - U * Iv) + U * (G * Iv - Gv * I) := by
    exact add_pos_of_pos_of_nonneg (mul_pos hG hgap) (mul_nonneg hU hcompare)
  have hid : Gv * (P * G - U * I) =
      G * (P * Gv - U * Iv) + U * (G * Iv - Gv * I) := by ring
  have hscaled : 0 < Gv * (P * G - U * I) := by rw [hid]; exact hsum
  exact (mul_pos_iff_of_pos_left hGv).mp hscaled

#print axioms affine_positive_between
#print axioms bilinear_positive_square
#print axioms upper_loss_negative
#print axioms transfer_gap
end Maths.SixSpeciesClassification.RectangleEndpoints
