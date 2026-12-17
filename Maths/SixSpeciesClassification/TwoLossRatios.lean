import Maths.SixSpeciesClassification.TwoLossPotential
import Maths.SixSpeciesClassification.TwoLossFactors

/-! Clear the shared denominators in the fourteen two-loss comparisons.
These lemmas allow zero gains. All five denominators must be positive. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss

/-- A positive cofactor denominator for each single-source row and one
common positive denominator for the two contributions of the paired row. -/
structure Majorants (f : Factors) (x : Nat → ℝ)
    (W : Fin 4 → Fin 4 → ℝ) (β γ : ℝ) : Prop where
  a0 : 0 < ev x f.a0
  a1 : 0 < ev x f.a1
  a2 : 0 < ev x f.a2
  a3 : 0 < ev x f.a3
  k : 0 < ev x f.k
  e01 : W 0 1 ≤ ev x f.e01 / ev x f.a0
  e02 : W 0 2 ≤ ev x f.e02 / ev x f.a0
  e03 : W 0 3 ≤ ev x f.e03 / ev x f.a0
  e12 : W 1 2 ≤ ev x f.e12 / ev x f.a1
  e13 : W 1 3 ≤ ev x f.e13 / ev x f.a1
  e20 : W 2 0 ≤ ev x f.e20 / ev x f.a2
  e23 : W 2 3 ≤ ev x f.e23 / ev x f.a2
  e30 : W 3 0 ≤ ev x f.e30 / ev x f.a3
  e31 : W 3 1 ≤ ev x f.e31 / ev x f.a3
  u : β ≤ ev x f.u / ev x f.k
  v : γ ≤ ev x f.v / ev x f.k

private structure Ratio (w a b : ℝ) : Prop where
  nn : 0 ≤ w
  pos : 0 < b
  upper : w ≤ a / b

private theorem Ratio.mul {w a b z c d : ℝ} (h : Ratio w a b) (k : Ratio z c d) :
    Ratio (w*z) (a*c) (b*d) := by
  refine ⟨mul_nonneg h.nn k.nn,mul_pos h.pos k.pos,?_⟩
  rw [← div_mul_div_comm]
  exact mul_le_mul h.upper k.upper k.nn (h.nn.trans h.upper)

/-- An extra factor pads the shorter path to the same denominator. -/
private theorem Ratio.pad {w a b u : ℝ} (h : Ratio w a b) (hu : 0 < u) :
    Ratio w (a*u) (b*u) := by
  refine ⟨h.nn,mul_pos h.pos hu,?_⟩
  rw [mul_div_mul_right _ _ hu.ne']
  exact h.upper

private theorem Ratio.cycle {w a b : ℝ} (h : Ratio w a b) (lt : a < b) :
    w ≤ 1 := by
  apply h.upper.trans
  rw [div_le_iff₀ h.pos,one_mul]
  exact lt.le

private theorem Ratio.pair {w a b z c : ℝ} (h : Ratio w a b) (k : Ratio z c b)
    (lt : a + c < b) : w + z < 1 := by
  apply lt_of_le_of_lt (add_le_add h.upper k.upper)
  rw [← add_div,div_lt_iff₀ h.pos,one_mul]
  exact lt

variable {f : Factors} {x : Nat → ℝ} {W : Fin 4 → Fin 4 → ℝ} {β γ : ℝ}

set_option maxHeartbeats 1000000 in
/-- The polynomial witnesses imply all ordinary and joint hypotheses
of the potential theorem. No strict sign is required of a numerator. -/
theorem Compared.bounds (h : Compared f x) (m : Majorants f x W β γ)
    (nn : ∀ i j, E i j → 0 ≤ W i j) (hb : 0 ≤ β) (hg : 0 ≤ γ) : Bounds W β γ := by
  have e01 := Ratio.mk (nn 0 1 (by decide)) m.a0 m.e01
  have e02 := Ratio.mk (nn 0 2 (by decide)) m.a0 m.e02
  have e03 := Ratio.mk (nn 0 3 (by decide)) m.a0 m.e03
  have e12 := Ratio.mk (nn 1 2 (by decide)) m.a1 m.e12
  have e13 := Ratio.mk (nn 1 3 (by decide)) m.a1 m.e13
  have e20 := Ratio.mk (nn 2 0 (by decide)) m.a2 m.e20
  have e23 := Ratio.mk (nn 2 3 (by decide)) m.a2 m.e23
  have e30 := Ratio.mk (nn 3 0 (by decide)) m.a3 m.e30
  have e31 := Ratio.mk (nn 3 1 (by decide)) m.a3 m.e31
  have u := Ratio.mk hb m.k m.u
  have v := Ratio.mk hg m.k m.v
  obtain ⟨c02,c03,c13,c120,c130,c302,c123,c1230,c1203,p0,p1,p2,p3,p4⟩ := h
  simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    show ev x [] = 0 by simp [ev],add_zero] at c02 c03 c13 c120 c130 c302 c123 c1230 c1203
  simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at p0 p1 p2 p3 p4
  constructor
  · exact (e02.mul e20).cycle c02
  · exact (e03.mul e30).cycle c03
  · exact (e13.mul e31).cycle c13
  · exact ((e12.mul e20).mul e01).cycle (by simpa only [mul_assoc] using c120)
  · exact ((e13.mul e30).mul e01).cycle (by simpa only [mul_assoc] using c130)
  · exact ((e30.mul e02).mul e23).cycle (by simpa only [mul_assoc] using c302)
  · exact ((e12.mul e23).mul e31).cycle (by simpa only [mul_assoc] using c123)
  · exact (((e12.mul e23).mul e30).mul e01).cycle (by simpa only [mul_assoc] using c1230)
  · exact (((e12.mul e20).mul e03).mul e31).cycle (by simpa only [mul_assoc] using c1203)
  · exact (u.mul (e12.mul e20)).pair (v.mul (e13.pad m.a2)) p0
  · exact (u.mul (e12.mul e20)).pair (v.mul (e12.mul e23)) p1
  · apply (u.mul ((e12.mul e20).pad m.a0)).pair (v.mul ((e12.mul e20).mul e03))
    simpa only [mul_assoc,mul_left_comm,mul_comm] using p2
  · exact (u.mul (e13.mul e30)).pair (v.mul (e13.pad m.a3)) p3
  · apply (u.mul ((e12.mul e23).mul e30)).pair (v.mul ((e12.mul e23).pad m.a3))
    simpa only [mul_assoc] using p4

end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
