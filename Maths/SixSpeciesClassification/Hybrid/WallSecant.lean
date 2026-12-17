import Maths.SixSpeciesClassification.Hybrid.WallDriven

/-! On the supports missing two species and containing the shared
resident, the two rates lie on one affine line. The sign witnesses need
not be physical or carry mass. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallSecant
open Maths.Counterexample WallDriven
noncomputable section
set_option maxHeartbeats 1200000

def OnLine (p : Label) (S : Face) : Prop := p 0 ∉ S ∧ p 5 ∉ S ∧ p 4 ∈ S

variable {p : Label} {B : Interaction} {r : State}

theorem affine (row : Rows p B) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (r : State) :
    ∃ a b c g : ℝ, ∀ S, OnLine p S →
      (-coeff p B 4 4) * f p B r S 0 = a + b * x p B r S 3 ∧
      (-coeff p B 4 4) * f p B r S 5 = c + g * x p B r S 3 := by
  let d := -coeff p B 4 4
  refine ⟨d * r (p 0) + coeff p B 0 4 * r (p 4),
    d * coeff p B 0 3 + coeff p B 0 4 * coeff p B 4 3,
    d * r (p 5) + coeff p B 5 4 * r (p 4),coeff p B 5 4 * coeff p B 4 3,?_⟩
  rintro S ⟨i,j,k⟩
  have eq := resident (r := r) principal S 4 k
  rw [four row r S j,absent S 0 i] at eq
  dsimp only [d]
  constructor
  · rw [WallDriven.zero row r S j,absent S 0 i]
    linarith only [congrArg (fun y : ℝ => coeff p B 0 4 * y) eq]
  · rw [five row r S j]
    linarith only [congrArg (fun y : ℝ => coeff p B 5 4 * y) eq]

theorem not_saturated (row : Rows p B)
    (diag : ∀ i, B i i < 0) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (U X Y W : Face)
    (u : OnLine p U) (u0 : 0 < f p B r U 0) (u5 : 0 < f p B r U 5)
    (left : OnLine p X) (x0 : f p B r X 0 < 0) (x5 : 0 ≤ f p B r X 5)
    (right : OnLine p Y) (y0 : 0 ≤ f p B r Y 0) (y5 : f p B r Y 5 < 0)
    (wm : OnLine p W) (mass : 0 < w W)
    (others : ∀ S, 0 < w S → ¬ OnLine p S →
      0 ≤ f p B r S 0 ∧ 0 ≤ f p B r S 5) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  obtain ⟨a,b,c,g,eq⟩ := affine row principal r
  let d := -coeff p B 4 4
  let α := d * f p B r X 5 - d * f p B r Y 5
  let β := d * f p B r Y 0 - d * f p B r X 0
  have hd : 0 < d := neg_pos.mpr (diag (p 4))
  have ha : 0 < α :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (lt_of_lt_of_le y5 x5) hd)
  have hb : 0 < β :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (lt_of_lt_of_le x0 y0) hd)
  let L := fun S => α * (d * f p B r S 0) + β * (d * f p B r S 5)
  have positive (S : Face) (onLine : OnLine p S) : 0 < L S := by
    have const : L S = L U := by
      dsimp only [L,α,β,d]
      rw [(eq S onLine).1,(eq S onLine).2,(eq U u).1,(eq U u).2,
        (eq X left).2,(eq Y right).2,(eq Y right).1,(eq X left).1]
      ring
    rw [const]
    exact add_pos (mul_pos ha (mul_pos hd u0)) (mul_pos hb (mul_pos hd u5))
  intro sat
  have mean : (∑ S, w S * L S) ≤ 0 := by
    calc
      _ = α * d * (∑ S, w S * f p B r S 0) + β * d * (∑ S, w S * f p B r S 5) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro S _
        dsimp only [L]
        ring
      _ ≤ 0 := add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hd).le (sat (p 0)))
        (mul_nonpos_of_nonneg_of_nonpos (mul_pos hb hd).le (sat (p 5)))
  obtain ⟨S,pos,neg⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
    w L nn mean W mass (positive W wm)
  by_cases h : OnLine p S
  · exact neg.not_ge (positive S h).le
  obtain ⟨s0,s5⟩ := others S pos h
  exact neg.not_ge (add_nonneg (mul_nonneg ha.le (mul_nonneg hd.le s0))
    (mul_nonneg hb.le (mul_nonneg hd.le s5)))

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``affine,``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallSecant
