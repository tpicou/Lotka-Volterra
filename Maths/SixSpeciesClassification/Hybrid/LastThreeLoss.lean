import Maths.SixSpeciesClassification.Hybrid.LastThreeDual

/-! The threshold comparison for the second class in Rule A. We allow
the anchor and the comparison support to have zero weight. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree
open Maths.Counterexample
open WallDriven (Label coeff x f resident absent)
noncomputable section
set_option maxHeartbeats 3000000

variable {p : Label} {B : Interaction} {r : State}

def WithinA (p : Label) (S : Face) : Prop :=
  (p 1 ∈ S ∧ p 4 ∉ S ∧ p 5 ∉ S) ∨ (p 4 ∈ S ∧ p 0 ∉ S ∧ p 5 ∉ S)

theorem threshold (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) {W : Face}
    (anchor : Anchor p B r W) (U : Face) (fu : feasible B r U)
    (u1 : p 1 ∈ U) (u4 : p 4 ∉ U) (u5 : p 5 ∉ U) (low : f p B r U 4 ≤ 0)
    (S : Face) (fs : feasible B r S) (inside : WithinA p S) :
    p 5 ∉ S ∧ x p B r W 3 ≤ x p B r S 3 := by
  rcases inside with ⟨s1,_,s5⟩ | ⟨s4,s0,s5⟩
  · exact ⟨s5,compare row diag principal anchor S fs s1 s5⟩
  refine ⟨s5,?_⟩
  by_cases s1 : p 1 ∈ S
  · exact compare row diag principal anchor S fs s1 s5
  have le := compare row diag principal anchor U fu u1 u5
  rw [four row r U, absent U 4 u4, absent U 5 u5] at low
  have eq := resident (r := r) principal S 4 s4
  rw [four row r S, absent S 0 s0, absent S 1 s1, absent S 5 s5] at eq
  have strict : coeff p B 4 4 * x p B r S 4 < 0 :=
    mul_neg_of_neg_of_pos (diag (p 4)) (fs (p 4) s4)
  by_contra! h
  linarith only [low,eq,strict,mul_nonneg row.p40 (x_nonneg (p := p) U fu 0),
    mul_nonneg row.p41 (x_nonneg (p := p) U fu 1),
    mul_le_mul_of_nonneg_left (h.le.trans le) row.p43]

theorem dual_loss (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    {w : Face → ℝ} (law : WeightedFaces B r w) {W : Face}
    (anchor : Anchor p B r W) (h5 : r (p 5) ≤ 0)
    (U : Face) (fu : feasible B r U)
    (u1 : p 1 ∈ U) (u4 : p 4 ∉ U) (u5 : p 5 ∉ U) (low : f p B r U 4 ≤ 0)
    (S : Face) (mass : 0 < w S) (s0 : 0 ≤ f p B r S 0) (s4 : 0 ≤ f p B r S 4)
    (s5 : 0 < f p B r S 5) :
    ∃ T, 0 < w T ∧ ¬ WithinA p T ∧
      ((p 0 ∉ T ∧ f p B r T 0 < 0) ∨ (p 4 ∉ T ∧ f p B r T 4 < 0) ∨
       (p 5 ∉ T ∧ f p B r T 5 < 0)) := by
  have a := mul_nonneg (neg_nonneg.mpr h5) row.p40
  have b : 0 ≤ -r (p 5) * (-coeff p B 0 0) :=
    mul_nonneg (neg_nonneg.mpr h5) (neg_nonneg.mpr (diag (p 0)).le)
  have c : 0 < minor04 p B * x p B r W 4 :=
    mul_pos (minor04_pos row diag) (anchor.phys (p 4) anchor.w4)
  have strict : 0 < dual p B r W S :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg a s0) (mul_nonneg b s4)) (mul_pos c s5)
  have mean : (∑ T, w T * dual p B r W T) ≤ 0 := by
    calc
      _ = -r (p 5) * coeff p B 4 0 * (∑ T, w T * f p B r T 0) +
          -r (p 5) * (-coeff p B 0 0) * (∑ T, w T * f p B r T 4) +
          minor04 p B * x p B r W 4 * (∑ T, w T * f p B r T 5) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro T _
        unfold dual
        ring
      _ ≤ 0 := add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos a (law.mean (p 0)))
        (mul_nonpos_of_nonneg_of_nonpos b (law.mean (p 4))))
        (mul_nonpos_of_nonneg_of_nonpos c.le (law.mean (p 5)))
  obtain ⟨T,pos,neg⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
    w (dual p B r W) law.nn mean S mass strict
  refine ⟨T,pos,?_,?_⟩
  · intro inside
    have ft := law.physical T pos
    obtain ⟨no,cmp⟩ := threshold row diag principal anchor U fu u1 u4 u5 low T ft inside
    exact neg.not_ge (dual_nonneg row diag principal anchor h5 T ft no cmp)
  have miss (i : Species) (h : f p B r T i < 0) : p i ∉ T :=
    fun hi => h.ne (resident principal T i hi)
  by_cases h0 : f p B r T 0 < 0
  · exact Or.inl ⟨miss 0 h0,h0⟩
  by_cases h4 : f p B r T 4 < 0
  · exact Or.inr (Or.inl ⟨miss 4 h4,h4⟩)
  by_cases h : f p B r T 5 < 0
  · exact Or.inr (Or.inr ⟨miss 5 h,h⟩)
  exact (neg.not_ge (add_nonneg (add_nonneg (mul_nonneg a (le_of_not_gt h0))
    (mul_nonneg b (le_of_not_gt h4))) (mul_nonneg c.le (le_of_not_gt h)))).elim

open Lean Elab Command in
run_cmd do
  for decl in #[``threshold,``dual_loss] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree
