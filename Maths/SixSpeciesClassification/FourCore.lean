import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! The algebraic and finite-order implications used by the four-species checker. -/

namespace Maths.SixSpeciesClassification

/-- With a common resident set eliminated, let the two singleton abundances
be x and y. Positivity of the two-by-two principal minor prevents mutual
non-invasion, even if either invasion rate is zero. -/
theorem pair_invasion_of_pos_minor {a b c d x y : ℝ}
    (ha : a < 0) (hd : d < 0) (hdet : 0 < a*d-b*c) (hx : 0 < x) (hy : 0 < y) :
    0 < -a*x+b*y ∨ 0 < -d*y+c*x := by
  by_contra! h
  have h₁ : (-a)*x ≤ (-b)*y := by linarith [h.1]
  have h₂ : (-d)*y ≤ (-c)*x := by linarith [h.2]
  have hp := mul_le_mul h₁ h₂ (mul_pos (neg_pos.mpr hd) hy).le
    ((mul_pos (neg_pos.mpr ha) hx).le.trans h₁)
  nlinarith [mul_pos hdet (mul_pos hx hy)]

/-- An asymmetric suppression relation with no directed triangle on at most
three eligible species has a species which no eligible competitor suppresses. -/
theorem three_candidate_source {P : Fin 3 → Prop} {R : Fin 3 → Fin 3 → Prop}
    (hne : ∃ i, P i) (ha : ∀ i j, R i j → ¬ R j i)
    (hc : ∀ i j k, R i j → R j k → ¬ R k i) :
    ∃ i, P i ∧ ∀ j, P j → ¬ R j i := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,hji⟩ := h i hi
  obtain ⟨k,hk,hkj⟩ := h j hj
  obtain ⟨l,_,hlk⟩ := h k hk
  have hirr (v : Fin 3) : ¬ R v v := fun hv => ha v v hv hv
  have hij : i ≠ j := by rintro rfl; exact hirr _ hji
  have hjk : j ≠ k := by rintro rfl; exact hirr _ hkj
  have hkl : k ≠ l := by rintro rfl; exact hirr _ hlk
  have hik : i ≠ k := by rintro rfl; exact ha _ _ hkj hji
  have hjl : j ≠ l := by rintro rfl; exact ha _ _ hlk hkj
  have hil : i ≠ l := by rintro rfl; exact hc _ _ _ hlk hkj hji
  omega

end Maths.SixSpeciesClassification
