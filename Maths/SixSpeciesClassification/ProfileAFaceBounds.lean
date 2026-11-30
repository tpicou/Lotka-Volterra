import Maths.SixSpeciesClassification.ProfileAMatrix

/-! Exact bounds on every stationary displayed face with species0 absent.
These statements apply even to unphysical formal faces and include zero
resident populations. The positive equilibrium is normalized to one here;
the species row speeds are not used as a dynamical conjugacy. -/
namespace Maths.SixSpeciesClassification.ProfileAFaceBounds
open ProfileAExclusion ProfileAMatrix

theorem coord4_lt_one_of_zero0 (p : Parameters) (hp : Positive p) (x : State)
    (stationary : ∀ i, x i * growth p x i = 0) (h0 : x 0 = 0) : x 4 < 1 := by
  by_cases hx : x 4 = 0
  · simp [hx]
  · have hg := (mul_eq_zero.mp (stationary 4)).resolve_left hx
    simp [growth,h0] at hg
    linarith [hp.j]

theorem coord3_lt_one_of_zero_ends (p : Parameters) (hp : Positive p) (x : State)
    (stationary : ∀ i, x i * growth p x i = 0) (h0 : x 0 = 0) (h5 : x 5 = 0) :
    x 3 < 1 := by
  have h4 := coord4_lt_one_of_zero0 p hp x stationary h0
  by_cases hx3 : x 3 = 0
  · simp [hx3]
  have hg3 := (mul_eq_zero.mp (stationary 3)).resolve_left hx3
  simp [growth] at hg3
  by_cases hx2 : x 2 = 0
  · rw [hx2] at hg3
    nlinarith [mul_pos hp.i (sub_pos.mpr h4),hp.h]
  · have hg2 := (mul_eq_zero.mp (stationary 2)).resolve_left hx2
    simp [growth,h5] at hg2
    have hid : (1+p.f*p.h)*(1-x 3) = p.h*p.g+p.i*(1-x 4) := by
      linear_combination hg3 + p.h*hg2
    have hpos : 0 < p.h*p.g+p.i*(1-x 4) :=
      add_pos (mul_pos hp.h hp.g) (mul_pos hp.i (sub_pos.mpr h4))
    have hcoef : 0 < 1+p.f*p.h := add_pos zero_lt_one (mul_pos hp.f hp.h)
    nlinarith

theorem last_growth_positive_of_zero_ends (p : Parameters) (hp : Positive p) (x : State)
    (stationary : ∀ i, x i * growth p x i = 0) (h0 : x 0 = 0) (h5 : x 5 = 0) :
    0 < growth p x 5 := by
  have h3 := coord3_lt_one_of_zero_ends p hp x stationary h0 h5
  simp [growth,h0,h5]
  nlinarith [mul_pos hp.l (sub_pos.mpr h3),hp.k]

end Maths.SixSpeciesClassification.ProfileAFaceBounds
