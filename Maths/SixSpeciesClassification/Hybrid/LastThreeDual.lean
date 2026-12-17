import Maths.SixSpeciesClassification.Hybrid.LastThreeRows

/-! A single expansion for Rule A. The determinant of rows 0 and 4
multiplies the strictly positive anchor rate in the last term. The
expansion applies to every physical face missing 5 above the threshold
for population 3, including those with 0 and 4 both present. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree
open Maths.Counterexample
open WallDriven (Label coeff x f resident absent)
noncomputable section
set_option maxHeartbeats 3000000

variable {p : Label} {B : Interaction} {r : State}

def minor04 (p : Label) (B : Interaction) : ℝ :=
  coeff p B 0 0 * coeff p B 4 4 - coeff p B 0 4 * coeff p B 4 0

theorem minor04_pos (row : Rows p B) (diag : ∀ i, B i i < 0) :
    0 < minor04 p B :=
  sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg row.n04 row.p40)
    (mul_pos_of_neg_of_neg (diag (p 0)) (diag (p 4))))

def dual (p : Label) (B : Interaction) (r : State) (W S : Face) : ℝ :=
  -r (p 5) * coeff p B 4 0 * f p B r S 0 +
  -r (p 5) * (-coeff p B 0 0) * f p B r S 4 +
  minor04 p B * x p B r W 4 * f p B r S 5

theorem dual_eq (row : Rows p B) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    {W : Face} (anchor : Anchor p B r W) (S : Face) (no : p 5 ∉ S) :
    dual p B r W S =
    -r (p 5) * (coeff p B 4 0 * coeff p B 0 3 + (-coeff p B 0 0) * coeff p B 4 3) *
      (x p B r S 3 - x p B r W 3) +
    -r (p 5) * (-coeff p B 0 0) * coeff p B 4 1 * x p B r S 1 +
    minor04 p B * x p B r W 4 * coeff p B 5 2 * x p B r S 2 +
    minor04 p B * f p B r W 5 * x p B r S 4 := by
  have eq0 := resident (r := r) principal W 0 anchor.w0
  have eq4 := resident (r := r) principal W 4 anchor.w4
  rw [zero row r W] at eq0
  rw [four row r W, absent W 1 anchor.w1, absent W 5 anchor.w5] at eq4
  unfold dual minor04
  rw [zero row r S, four row r S, five row r S, five row r W,
    absent W 5 anchor.w5, absent W 2 anchor.w2, absent S 5 no]
  linear_combination (-r (p 5) * coeff p B 4 0) * eq0 +
    (-r (p 5) * (-coeff p B 0 0)) * eq4

theorem dual_nonneg (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) {W : Face}
    (anchor : Anchor p B r W) (h5 : r (p 5) ≤ 0)
    (S : Face) (fs : feasible B r S) (no : p 5 ∉ S)
    (cmp : x p B r W 3 ≤ x p B r S 3) : 0 ≤ dual p B r W S := by
  rw [dual_eq row principal anchor S no]
  have d : 0 ≤ -coeff p B 0 0 := neg_nonneg.mpr (diag (p 0)).le
  have z := neg_nonneg.mpr h5
  have h := (minor04_pos row diag).le
  have t := mul_nonneg h (x_nonneg (p := p) W anchor.phys 4)
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg z (add_nonneg (mul_nonneg row.p40 row.p03)
      (mul_nonneg d row.p43))) (sub_nonneg.mpr cmp))
    (mul_nonneg (mul_nonneg (mul_nonneg z d) row.p41) (x_nonneg S fs 1)))
    (mul_nonneg (mul_nonneg t row.p52) (x_nonneg S fs 2)))
    (mul_nonneg (mul_nonneg h anchor.rise.le) (x_nonneg S fs 4))

open Lean Elab Command in
run_cmd do
  for decl in #[``minor04_pos,``dual_eq,``dual_nonneg] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree
