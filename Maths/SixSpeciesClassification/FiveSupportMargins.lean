import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three margins controlling the row-2-input slope in H03. -/
namespace Maths.SixSpeciesClassification.FiveSupportTransport

/-- All three margins follow from one comparison Z > c M. Here t and v
are the two positive source populations and u is the source growth slack.
The proof also holds when the input l is zero. -/
theorem row_two_margins {a c g h i j k l u v t : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g) (hh : 0 < h)
    (hj : 0 < j) (hI : 0 < i-j) (hk : 0 < k) (hl : 0 ≤ l)
    (hu : 0 < u) (hv : 0 < v)
    (source : l = 1+c*(t-1)-v) (slack : k = 1+(i-j)+j*t+u)
    (hM : 0 < h*j-g*(1+a*i)) :
    let P := 1+a*i
    let M := h*j-g*P
    let A := c*P+a*j*l
    let Z := h*(j+c*k)+(1-g)*A
    let DA := P+k*h
    let W := j+k*g
    0 < Z ∧ 0 < Z*DA-c*k*M*h ∧ 0 < Z*W+c*k*M*(1-g) ∧
      0 < j*Z*DA+c*k*M*(h*k+P*(1-g)) := by
  let P := 1+a*i
  let M := h*j-g*P
  let A := c*P+a*j*l
  let Z := h*(j+c*k)+(1-g)*A
  have hi : 0 < i := by linarith
  have hP : 0 < P := by dsimp [P]; positivity
  have hA : 0 < A := add_pos_of_pos_of_nonneg (mul_pos hc hP) (by positivity)
  have hag : 0 < h-a*g := by
    have eqn : j*(h-a*g) = M+g*(1+a*(i-j)) := by dsimp [M,P]; ring
    have pos : 0 < M+g*(1+a*(i-j)) := add_pos hM (by positivity)
    by_contra! hn
    linarith only [eqn,pos,mul_nonpos_of_nonneg_of_nonpos hj.le hn]
  have diff : Z-c*M = h*(c*(1+(i-j)+u)+j*v) + j*l*(h-a*g) + A := by
    dsimp [Z,A,M,P]
    linear_combination h*c*slack - h*j*source
  have hdiff : 0 < Z-c*M := diff.trans_gt
    (add_pos_of_nonneg_of_pos (by positivity) hA)
  have hZ : 0 < Z := by linarith [mul_pos hc hM]
  refine ⟨hZ,?_,?_,?_⟩
  · calc
      0 < Z*P+k*h*(Z-c*M) := by positivity
      _ = _ := by ring
  · calc
      0 < j*Z+c*k*M+k*g*(Z-c*M) := by positivity
      _ = _ := by ring
  · calc
      0 < j*Z*P+k*Z*M+k*P*g*(Z-c*M)+c*k*M*(h*k+P) := by positivity
      _ = _ := by dsimp [M]; ring

end Maths.SixSpeciesClassification.FiveSupportTransport
