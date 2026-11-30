import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generic scalar implications for the actual57 and positive-input proofs.
Actual face formulas, literal pattern bindings, complete finite coverage, and
boundary dynamics are verified separately. -/
namespace Maths.SixSpeciesClassification.CoupledSourceCompensation

/-- Physical source abundance is enough; the displacement s may be negative. -/
theorem physical_source_gap (d e p q s u y z : ℝ)
    (he : 0 < e) (hp : 0 ≤ p) (hu : 0 < u) (hz : 0 < z)
    (hs : 0 < 1 + s) (hJ : 0 < q + p * s) (hE : 0 < d - 1 - e * p)
    (hrow : d * y = u + e * z) (hsource : s = e * q - d) :
    0 < d * y * (q + p * s) - (z - p * u) * (d - 1 - e * p) := by
  have hid : d * y * (q + p * s) - (z - p * u) * (d - 1 - e * p) =
      u * ((q + p * s) + p * (d - 1 - e * p)) +
        z * (1 + s) * (1 + e * p) := by
    rw [hrow, hsource]
    ring
  rw [hid]
  positivity

/-- Keep both actual terminal rows when compensating the resident57 block.
The optional positive input t includes its zero boundary. -/
theorem actual_middle_compensation (a F g h i j n o p t u v v0 y z : ℝ)
    (hF : 0 < F) (hg : 0 < g) (hi : 0 < i) (hj : 0 < j)
    (ha : 0 ≤ a) (hn : 0 ≤ n) (ho : 0 ≤ o) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hu : 0 < u) (hz : 0 < z) (hZ : 0 ≤ z - p * u)
    (hmiddle : (1 + i * g) * v0 + i * (F - g) - 1 - h -
      (j + a * t) * p - o = 0)
    (hrow4 : h = v + o * u + i * y + j * z + t)
    (hrow3 : g * v = y + F * u + n * (z - p * u)) :
    y < F - g + g * v0 := by
  have hid : (1 + i * g) * (F - g + g * v0 - y) =
      (F + g * o) * (1 + u) + n * (z - p * u) +
        g * j * (z + p) + g * t * (1 + a * p) := by
    rw [hrow4] at hmiddle
    have hscaled := congrArg (fun r : ℝ => g * r) hmiddle
    nlinarith only [hscaled, hrow3]
  have hpositive : 0 < (1 + i * g) * (F - g + g * v0 - y) := by
    rw [hid]
    positivity
  have hscale : 0 < 1 + i * g := by positivity
  have hgap := (mul_pos_iff_of_pos_left hscale).mp hpositive
  linarith only [hgap]

/-- The potentially negative cq-1 term is compensated by physical middle loss.
The other cq region is immediate from nonnegative summands. -/
theorem small_source_coefficient_increment (a b c F g p q v0 C R J A n : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hFpos : 0 < F)
    (hg : 0 < g) (hp : 0 < p) (hC : 0 < C) (hR : 0 < R)
    (hJ : 0 ≤ J) (hn : 0 ≤ n) (hA : 1 < A) (hpq : p < q)
    (hcq : c * q < 1) (hF : g * (1 - v0) < F)
    (hCdef : C = b * (1 - v0) - 1 + c * p) :
    0 < b * (F * A + R + C) + b * C * n * J +
      g * (p * R * (c + a) + C * (c * q - 1)) := by
  have hq : 0 < q := lt_trans hp hpq
  have hcp : c * p < 1 :=
    lt_trans (mul_lt_mul_of_pos_left hpq hc) hcq
  have hCb : C < b * (1 - v0) := by linarith only [hCdef, hcp]
  have hfirst := mul_lt_mul_of_pos_left hCb hg
  have hsecond := mul_lt_mul_of_pos_left hF hb
  have hbf : g * C < b * F := by nlinarith only [hfirst, hsecond]
  have hbFpos : 0 < b * F := mul_pos hb hFpos
  have hlarge := mul_lt_mul_of_pos_left hA hbFpos
  have hgap : 0 < b * F * A - g * C := by
    nlinarith only [hbf, hlarge]
  calc
    0 < (b * F * A - g * C) + b * (R + C) + b * C * n * J +
        g * (p * R * (c + a) + C * c * q) := by positivity
    _ = b * (F * A + R + C) + b * C * n * J +
        g * (p * R * (c + a) + C * (c * q - 1)) := by ring

#print axioms physical_source_gap
#print axioms actual_middle_compensation
#print axioms small_source_coefficient_increment
end Maths.SixSpeciesClassification.CoupledSourceCompensation
