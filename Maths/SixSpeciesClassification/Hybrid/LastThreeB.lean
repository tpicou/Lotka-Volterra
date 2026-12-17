import Maths.SixSpeciesClassification.Hybrid.LastThreeRows

/-! Rule B for points 212, 680 and 682. The anchor need not be in the
mixture. If a chosen face belongs to its comparison class, a chosen
face outside the class has strictly negative growth in row 0 or 5. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree
open Maths.Counterexample
open WallDriven (Label coeff x f resident absent)
noncomputable section
set_option maxHeartbeats 1600000

variable {p : Label} {B : Interaction} {r : State}

/-- Q1. At a physical face containing 3 but lacking 0 and 1, species
3 is at least as abundant as on the physical face with mask 25.
This uses neither anchor growth guard nor the sign of the intrinsic rate. -/
theorem q1 (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (W : Face) (fw : feasible B r W) (w0 : p 0 ∈ W) (w1 : p 1 ∉ W)
    (w2 : p 2 ∉ W) (w3 : p 3 ∈ W) (w4 : p 4 ∈ W) (w5 : p 5 ∉ W)
    (S : Face) (fs : feasible B r S) (s0 : p 0 ∉ S) (s1 : p 1 ∉ S) (s3 : p 3 ∈ S) :
    x p B r W 3 ≤ x p B r S 3 := by
  by_contra! lt
  have high : x p B r W 4 < x p B r S 4 := by
    by_contra! le
    have atW := resident (r := r) principal W 3 w3
    have atS := resident (r := r) principal S 3 s3
    rw [three row r W, absent W 1 w1, absent W 2 w2] at atW
    rw [three row r S, absent S 1 s1] at atS
    have strict : coeff p B 3 3 * x p B r W 3 < coeff p B 3 3 * x p B r S 3 :=
      mul_lt_mul_of_neg_left lt (diag (p 3))
    linarith only [atW, atS, strict, mul_nonneg row.p32 (x_nonneg (p := p) S fs 2),
      mul_le_mul_of_nonpos_left le row.n34]
  have s4 : p 4 ∈ S := by
    by_contra no
    rw [absent S 4 no] at high
    exact high.not_ge (fw (p 4) w4).le
  have atW := resident (r := r) principal W 4 w4
  have atS := resident (r := r) principal S 4 s4
  rw [four row r W, absent W 1 w1, absent W 5 w5] at atW
  rw [four row r S, absent S 0 s0, absent S 1 s1] at atS
  have strict : coeff p B 4 4 * x p B r S 4 < coeff p B 4 4 * x p B r W 4 :=
    mul_lt_mul_of_neg_left high (diag (p 4))
  have gain : 0 ≤ coeff p B 4 0 * x p B r W 0 := mul_nonneg row.p40 (fw (p 0) w0).le
  linarith only [atW, atS, strict, gain, mul_le_mul_of_nonneg_left lt.le row.p43,
    mul_nonpos_of_nonpos_of_nonneg row.n45 (x_nonneg (p := p) S fs 5)]

/-- A face lacks 0 and 5, and contains 1 or 3 unless the anchor is 17. -/
def ClassB (p : Label) (W S : Face) : Prop :=
  p 0 ∉ S ∧ p 5 ∉ S ∧ (p 1 ∈ S ∨ p 3 ∈ S ∨ p 3 ∉ W)

theorem compare_b (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) {W : Face}
    (anchor : Anchor p B r W) (S : Face) (fs : feasible B r S)
    (inside : ClassB p W S) : x p B r W 3 ≤ x p B r S 3 := by
  by_cases w3 : p 3 ∈ W
  · by_cases s1 : p 1 ∈ S
    · exact compare row diag principal anchor S fs s1 inside.2.1
    have s3 := (inside.2.2.resolve_left s1).resolve_right (fun no => no w3)
    exact q1 row diag principal W anchor.phys anchor.w0 anchor.w1 anchor.w2 w3
      anchor.w4 anchor.w5 S fs inside.1 s1 s3
  rw [absent W 3 w3]
  exact x_nonneg S fs 3

def scoreB (p : Label) (B : Interaction) (r : State) (S : Face) : ℝ :=
  coeff p B 5 4 * f p B r S 0 + (-coeff p B 0 4) * f p B r S 5

/-- Even if all gains are optional, the anchor forces the gain from 4
to 5 to be strictly positive when the intrinsic rate of 5 is nonpositive. -/
theorem gain54_pos (row : Rows p B) {W : Face} (anchor : Anchor p B r W)
    (h5 : r (p 5) ≤ 0) : 0 < coeff p B 5 4 := by
  have rise := anchor.rise
  rw [five row r W, absent W 2 anchor.w2, absent W 5 anchor.w5] at rise
  by_contra! nonpos
  have le : coeff p B 5 4 * x p B r W 4 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg nonpos (anchor.phys (p 4) anchor.w4).le
  linarith only [rise, le, h5]

/-- Cancel the population of species 4. The strictly positive first term
comes from the resident population of 0 at the anchor, even when the
coefficient of 4 in row 0 vanishes. -/
theorem scoreB_pos (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) {W : Face}
    (anchor : Anchor p B r W) (h5 : r (p 5) ≤ 0)
    (S : Face) (fs : feasible B r S) (inside : ClassB p W S) :
    0 < scoreB p B r S := by
  have ep := gain54_pos row anchor h5
  have sn := neg_nonneg.mpr row.n04
  have strict : 0 < -coeff p B 0 0 * x p B r W 0 :=
    mul_pos (neg_pos.mpr (diag (p 0))) (anchor.phys (p 0) anchor.w0)
  have eq : scoreB p B r S =
      coeff p B 5 4 * (-coeff p B 0 0 * x p B r W 0) +
      (-coeff p B 0 4) * f p B r W 5 +
      coeff p B 5 4 * coeff p B 0 3 * (x p B r S 3 - x p B r W 3) +
      (-coeff p B 0 4) * coeff p B 5 2 * x p B r S 2 := by
    have eq0 := resident (r := r) principal W 0 anchor.w0
    rw [zero row r W] at eq0
    rw [scoreB, zero row r S, five row r S, five row r W, absent S 0 inside.1,
      absent S 5 inside.2.1, absent W 2 anchor.w2, absent W 5 anchor.w5]
    linarith only [congrArg (fun y : ℝ => coeff p B 5 4 * y) eq0]
  rw [eq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos ep strict) (mul_nonneg sn anchor.rise.le))
    (mul_nonneg (mul_nonneg ep.le row.p03)
      (sub_nonneg.mpr (compare_b row diag principal anchor S fs inside))))
    (mul_nonneg (mul_nonneg sn row.p52) (x_nonneg S fs 2))

/-- Guarded Rule B. No lower bound on a nonzero weight or invasion
rate is used. Both species are tested only where they are absent. -/
theorem rule_b (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    {w : Face → ℝ} (law : WeightedFaces B r w) {W : Face}
    (anchor : Anchor p B r W) (h5 : r (p 5) ≤ 0)
    (S : Face) (mass : 0 < w S) (inside : ClassB p W S) :
    ∃ T, 0 < w T ∧ ¬ ClassB p W T ∧
      ((p 0 ∉ T ∧ f p B r T 0 < 0) ∨ (p 5 ∉ T ∧ f p B r T 5 < 0)) := by
  have sn := neg_nonneg.mpr row.n04
  have mean : (∑ T, w T * scoreB p B r T) ≤ 0 := by
    calc
      _ = coeff p B 5 4 * (∑ T, w T * f p B r T 0) +
          (-coeff p B 0 4) * (∑ T, w T * f p B r T 5) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro T _
        unfold scoreB
        ring
      _ ≤ 0 := add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos row.p54 (law.mean (p 0)))
        (mul_nonpos_of_nonneg_of_nonpos sn (law.mean (p 5)))
  have strict := scoreB_pos row diag principal anchor h5 S (law.physical S mass) inside
  obtain ⟨T,pos,neg⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
    w (scoreB p B r) law.nn mean S mass strict
  refine ⟨T,pos,fun inT => neg.not_ge
    (scoreB_pos row diag principal anchor h5 T (law.physical T pos) inT).le,?_⟩
  have miss (i : Species) (h : f p B r T i < 0) : p i ∉ T :=
    fun hi => h.ne (resident principal T i hi)
  by_cases h0 : f p B r T 0 < 0
  · exact Or.inl ⟨miss 0 h0,h0⟩
  by_cases h : f p B r T 5 < 0
  · exact Or.inr ⟨miss 5 h,h⟩
  exact (neg.not_ge (add_nonneg (mul_nonneg row.p54 (le_of_not_gt h0))
    (mul_nonneg sn (le_of_not_gt h)))).elim

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``q1,``ClassB,``compare_b,``scoreB,``gain54_pos,``scoreB_pos,``rule_b] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree
