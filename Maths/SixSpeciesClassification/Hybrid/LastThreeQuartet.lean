import Maths.SixSpeciesClassification.Hybrid.LastThreeB

/-! The optional quartet comparisons. A physical pair of masks 25
and 56 forces both required positive growth rates even before an
anchor or a sign for the intrinsic growth of species 5 is specified. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree
open Maths.Counterexample
open WallDriven (Label coeff x f resident absent)
noncomputable section
set_option maxHeartbeats 1600000

/-- Physical mask 17 or 25, with no invasion-rate tests. -/
structure Pivot (p : Label) (B : Interaction) (r : State) (W : Face) : Prop where
  phys : feasible B r W
  w0 : p 0 ∈ W
  w1 : p 1 ∉ W
  w2 : p 2 ∉ W
  w4 : p 4 ∈ W
  w5 : p 5 ∉ W

variable {p : Label} {B : Interaction} {r : State} {W : Face}

/-- If 3 is present at the comparison face it must also be present at
the pivot. When the pivot is mask 25 this restriction is automatic. -/
theorem pivot_bound (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (hw : Pivot p B r W)
    (S : Face) (fs : feasible B r S) (s0 : p 0 ∉ S) (s1 : p 1 ∉ S)
    (s2 : p 2 ∉ S) (gate : p 3 ∈ S → p 3 ∈ W) : x p B r S 4 ≤ x p B r W 4 := by
  by_contra! hi
  have s4 : p 4 ∈ S := by
    by_contra no
    rw [absent S 4 no] at hi
    exact hi.not_ge (hw.phys (p 4) hw.w4).le
  have lt : x p B r W 3 < x p B r S 3 := by
    by_contra! le
    have atW := resident (r := r) principal W 4 hw.w4
    have atS := resident (r := r) principal S 4 s4
    rw [four row r W, absent W 1 hw.w1, absent W 5 hw.w5] at atW
    rw [four row r S, absent S 0 s0, absent S 1 s1] at atS
    have strict : coeff p B 4 4 * x p B r S 4 < coeff p B 4 4 * x p B r W 4 :=
      mul_lt_mul_of_neg_left hi (diag (p 4))
    have gain : 0 ≤ coeff p B 4 0 * x p B r W 0 :=
      mul_nonneg row.p40 (hw.phys (p 0) hw.w0).le
    linarith only [atW, atS, strict, gain, mul_le_mul_of_nonneg_left le row.p43,
      mul_nonpos_of_nonpos_of_nonneg row.n45 (x_nonneg (p := p) S fs 5)]
  have s3 : p 3 ∈ S := by
    by_contra no
    rw [absent S 3 no] at lt
    exact lt.not_ge (x_nonneg W hw.phys 3)
  have atW := resident (r := r) principal W 3 (gate s3)
  have atS := resident (r := r) principal S 3 s3
  rw [three row r W, absent W 1 hw.w1, absent W 2 hw.w2] at atW
  rw [three row r S, absent S 1 s1, absent S 2 s2] at atS
  have strict : coeff p B 3 3 * x p B r S 3 < coeff p B 3 3 * x p B r W 3 :=
    mul_lt_mul_of_neg_left lt (diag (p 3))
  linarith only [atW, atS, strict, mul_le_mul_of_nonpos_left hi.le row.n34]

/-- Q2 covers each physical comparison face 8, 24, 40 and 56. -/
theorem q2 (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (hw : Pivot p B r W)
    (w3 : p 3 ∈ W) (S : Face) (fs : feasible B r S) (s0 : p 0 ∉ S)
    (s1 : p 1 ∉ S) (s2 : p 2 ∉ S) (s3 : p 3 ∈ S) : 0 < f p B r S 0 := by
  have h3 := q1 row diag principal W hw.phys hw.w0 hw.w1 hw.w2 w3 hw.w4 hw.w5
    S fs s0 s1 s3
  have h4 := pivot_bound row diag principal hw S fs s0 s1 s2 (fun _ => w3)
  have atW := resident (r := r) principal W 0 hw.w0
  rw [zero row r W] at atW
  rw [zero row r S, absent S 0 s0]
  have loss : coeff p B 0 0 * x p B r W 0 < 0 :=
    mul_neg_of_neg_of_pos (diag (p 0)) (hw.phys (p 0) hw.w0)
  linarith only [atW, loss, mul_le_mul_of_nonneg_left h3 row.p03,
    mul_le_mul_of_nonpos_left h4 row.n04]

/-- For pivot 25 take any physical face 32, 40, 48 or 56.
For pivot 17 take 32 or 48. A strict rate follows from the positive
resident population of species 5 on the other face. -/
theorem rise_of_pair (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (hw : Pivot p B r W)
    (S : Face) (fs : feasible B r S) (s0 : p 0 ∉ S) (s1 : p 1 ∉ S)
    (s2 : p 2 ∉ S) (s5 : p 5 ∈ S) (gate : p 3 ∈ S → p 3 ∈ W) :
    0 < f p B r W 5 := by
  have h4 := pivot_bound row diag principal hw S fs s0 s1 s2 gate
  have atS := resident (r := r) principal S 5 s5
  rw [five row r S, absent S 2 s2] at atS
  rw [five row r W, absent W 2 hw.w2, absent W 5 hw.w5]
  have loss : coeff p B 5 5 * x p B r S 5 < 0 :=
    mul_neg_of_neg_of_pos (diag (p 5)) (fs (p 5) s5)
  linarith only [atS, loss, mul_le_mul_of_nonneg_left h4 row.p54]

/-- Q3 transfers weak and strict signs in the appropriate direction
between physical masks 17 and 25. -/
theorem q3 (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (hw : Pivot p B r W)
    {U : Face} (hu : Pivot p B r U) (u3 : p 3 ∉ U) :
    f p B r U 5 ≤ f p B r W 5 := by
  have h3 : x p B r U 3 ≤ x p B r W 3 := by
    rw [absent U 3 u3]
    exact x_nonneg W hw.phys 3
  have h4 : x p B r U 4 ≤ x p B r W 4 := by
    by_contra! lt
    have h0 : x p B r U 0 ≤ x p B r W 0 := by
      by_contra! bad
      have atU := resident (r := r) principal U 0 hu.w0
      have atW := resident (r := r) principal W 0 hw.w0
      rw [zero row r U] at atU
      rw [zero row r W] at atW
      have strict : coeff p B 0 0 * x p B r U 0 < coeff p B 0 0 * x p B r W 0 :=
        mul_lt_mul_of_neg_left bad (diag (p 0))
      linarith only [atU, atW, strict, mul_le_mul_of_nonneg_left h3 row.p03,
        mul_le_mul_of_nonpos_left lt.le row.n04]
    have atU := resident (r := r) principal U 4 hu.w4
    have atW := resident (r := r) principal W 4 hw.w4
    rw [four row r U, absent U 1 hu.w1, absent U 5 hu.w5] at atU
    rw [four row r W, absent W 1 hw.w1, absent W 5 hw.w5] at atW
    have strict : coeff p B 4 4 * x p B r U 4 < coeff p B 4 4 * x p B r W 4 :=
      mul_lt_mul_of_neg_left lt (diag (p 4))
    linarith only [atU, atW, strict, mul_le_mul_of_nonneg_left h0 row.p40,
      mul_le_mul_of_nonneg_left h3 row.p43]
  rw [five row r U, absent U 2 hu.w2, absent U 5 hu.w5, five row r W,
    absent W 2 hw.w2, absent W 5 hw.w5]
  linarith only [mul_le_mul_of_nonneg_left h4 row.p54]

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``Pivot,``pivot_bound,``q2,``rise_of_pair,``q3] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree
