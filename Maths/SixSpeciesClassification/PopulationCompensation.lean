import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generic scalar inequalities for the nested-community exclusions.
The face formulas, their applicability, and complete root coverage are
verified separately. This module makes no whole-class dynamical claim. -/
namespace Maths.SixSpeciesClassification.PopulationCompensation

/-- Physical resident coordinates give a strict coefficient compensation. -/
theorem coefficient_compensation
    (b j k X Y x : ℝ)
    (hb : 0 < b) (hj : 0 < j) (hk : 0 ≤ k) (hX : 0 ≤ X)
    (hx : 0 < x) (hC : 0 < j - (1 + k)) (hw : 0 < 1 + k + j * Y) :
    0 < b * (1 + k + j * X) - (j - (1 + k)) * (b * (X - Y) - x) := by
  have hid : j * (b * (1 + k + j * X) -
      (j - (1 + k)) * (b * (X - Y) - x)) =
      b * ((1 + k) ^ 2 + j * (1 + k) * X +
        (j - (1 + k)) * (1 + k + j * Y)) + j * (j - (1 + k)) * x := by ring
  have hpos : 0 < j * (b * (1 + k + j * X) -
      (j - (1 + k)) * (b * (X - Y) - x)) := by
    rw [hid]
    positivity
  by_contra hn
  have hz := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hj) (le_of_not_gt hn)
  linarith only [hz, hpos]

/-- The population difference compensates the signed loss term. -/
theorem population_compensation
    (b j k X Y z x v ell G C H T : ℝ)
    (hb : 0 < b) (hj : 0 < j) (hk : 0 ≤ k) (hX : 0 ≤ X)
    (hx : 0 < x) (hv : 0 ≤ v) (hell : 0 ≤ ell)
    (hC : 0 < C) (hH : 0 < H) (hw : 0 < 1 + k + j * Y) (hzX : X < z)
    (hGdef : G = 1 + k + j * X) (hCdef : C = j - (1 + k))
    (hHdef : H = b * (X - Y) - x) (hTdef : T = b * (z - Y) + ell * v) :
    0 < G * T - C * H * z := by
  have hcoef : 0 < b * G - C * H := by
    rw [hGdef, hCdef, hHdef]
    exact coefficient_compensation b j k X Y x hb hj hk hX hx (by simpa [hCdef] using hC) hw
  have hG : 0 < G := by rw [hGdef]; positivity
  have hdiff : 0 < z - X := sub_pos.mpr hzX
  calc
    0 < (z - X) * (b * G - C * H) + G * x +
        H * (1 + k) * (1 + X) + ell * G * v := by positivity
    _ = G * T - C * H * z := by rw [hGdef, hCdef, hHdef, hTdef]; ring

/-- A strict compensated population gap implies the universal scalar gap. -/
theorem strict_gap
    (I f G T C F H M Apos z : ℝ)
    (hf : 0 < f) (hF : 0 < F) (hC : 0 < C) (hH : 0 < H)
    (hApos : 0 < Apos) (hIF : F < I) (hGT : 0 < G * T)
    (hcomp : 0 < G * T - C * H * z) (hM : M = f * z - Apos) :
    0 < I * f * G * T - C * F * H * M := by
  have hdiff : 0 < I - F := sub_pos.mpr hIF
  calc
    0 < f * (I - F) * (G * T) + f * F * (G * T - C * H * z) +
        C * F * H * Apos := by positivity
    _ = I * f * G * T - C * F * H * M := by rw [hM]; ring

/-- Two nested sources have the same strict loss-to-gain bound as the
single-source alternative. No positivity assumption on the signed B is needed. -/
theorem source_compression
    (A B E h f C G eta beta : ℝ)
    (hA : 0 < A) (hh : 0 < h) (hf : 0 < f) (hC : 0 < C)
    (hE : h * f < E) (hcancel : E + B = h * A)
    (hrow3 : E * eta ≤ B) (hrow4 : G * beta ≤ C * (1 + eta)) :
    f * G * beta < C * A := by
  have hEpos : 0 < E := lt_trans (mul_pos hh hf) hE
  have hsource : E * (1 + eta) ≤ h * A := by nlinarith only [hrow3, hcancel]
  have hbound1 := mul_le_mul_of_nonneg_left hrow4 (le_of_lt hEpos)
  have hbound2 := mul_le_mul_of_nonneg_left hsource (le_of_lt hC)
  have hbound : E * (G * beta) ≤ C * h * A := by nlinarith only [hbound1, hbound2]
  have hleft : E * (f * G * beta) < E * (C * A) := calc
    E * (f * G * beta) = f * (E * (G * beta)) := by ring
    _ ≤ f * (C * h * A) := mul_le_mul_of_nonneg_left hbound (le_of_lt hf)
    _ = (h * f) * (C * A) := by ring
    _ < E * (C * A) := mul_lt_mul_of_pos_right hE (mul_pos hC hA)
  by_contra hn
  have hbad := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (le_of_lt hEpos)
  linarith only [hleft, hbad]

/-- Positive weighted rows cannot coexist with the strict scalar gap,
including zero and one terminal-insertion fractions. -/
theorem weighted_rows_contradiction
    (f G C A beta I F H K M theta a e omega gamma : ℝ)
    (hf : 0 < f) (hG : 0 < G) (hC : 0 < C) (hF : 0 < F)
    (hH : 0 < H) (hI : 0 ≤ I) (homega : 0 < omega)
    (htheta : 0 ≤ theta) (he : 0 ≤ e) (himprove : 0 ≤ a * I - H)
    (hsource : f * G * beta < C * A)
    (hrow2 : A ≤ (M - e * I * theta) * omega)
    (hrow0 : (K + a * I * theta) * omega ≤ H * gamma)
    (hrow1 : I * (gamma + (1 - theta) * omega) ≤ F * beta)
    (hgap : 0 < I * f * G * (K + H) - C * F * H * M) : False := by
  have h0 := mul_le_mul_of_nonneg_left hrow0 (show 0 ≤ I * f * G by positivity)
  have h1 := mul_le_mul_of_nonneg_left hrow1 (show 0 ≤ f * G * H by positivity)
  have hs := mul_lt_mul_of_pos_right hsource (show 0 < F * H by positivity)
  have h2 := mul_le_mul_of_nonneg_right hrow2 (show 0 ≤ C * F * H by positivity)
  have hbad : (I * f * G * (K + H + theta * (a * I - H)) -
      C * F * H * (M - e * I * theta)) * omega < 0 := by
    nlinarith only [h0, h1, hs, h2]
  have hinc1 : 0 ≤ I * f * G * theta * (a * I - H) := by positivity
  have hinc2 : 0 ≤ C * F * H * e * I * theta := by positivity
  have hwhole : 0 < I * f * G * (K + H + theta * (a * I - H)) -
      C * F * H * (M - e * I * theta) := by
    nlinarith only [hgap, hinc1, hinc2]
  have hpos := mul_pos hwhole homega
  linarith only [hbad, hpos]

#print axioms coefficient_compensation
#print axioms population_compensation
#print axioms strict_gap
#print axioms source_compression
#print axioms weighted_rows_contradiction
end Maths.SixSpeciesClassification.PopulationCompensation
