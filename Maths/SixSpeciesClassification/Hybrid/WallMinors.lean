import Maths.SixSpeciesClassification.Hybrid.LogWall
import Maths.SixSpeciesClassification.Hybrid.Pivot

/-! Five fixed columns define a linear functional by adjoining a sixth.
Cramer's map is linear even when the five fixed columns are dependent.
Neither division by a minor nor a general-position assumption is needed. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallMinors
open Maths.Counterexample Matrix
open ProfileAUVWBasis (basis coord)
noncomputable section

abbrev Square := Matrix Species Species ℝ

def col (X : Square) (j : Species) : State := fun k => X k j

def unitVec (j : Species) : State := col 1 j

/-- The last column of H is immaterial. The orientation factor may be
either sign. The identities below also hold when it is zero. -/
def value (H : Square) (d : ℝ) (v : State) : ℝ := d * H.cramer v 5

def weights (H : Square) (d : ℝ) : State := fun j => value H d (unitVec j)

theorem determinant (H : Square) (d : ℝ) (v : State) :
    value H d v = d * (H.updateCol 5 v).det := by
  rw [value, cramer_apply]

theorem linear_combination (H : Square) (d : ℝ) (X : Square) (z : State) :
    value H d (X *ᵥ z) = ∑ j, value H d (col X j) * z j := by
  unfold value
  change d * H.cramer (fun k => ∑ j, X k j * z j) 5 = _
  rw [← sum_cramer_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have scale : (fun k => X k j * z j) = z j • col X j := by
    funext k
    simp [col,mul_comm]
  rw [scale,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem offset_eq (H : Square) (d : ℝ) (r : State) :
    LogWall.offset r (weights H d) = value H d r := by
  simpa only [one_mulVec,LogWall.offset,weights,unitVec] using
    (linear_combination H d 1 r).symm

theorem column_eq (H : Square) (d : ℝ) (B : Interaction) (k : Species) :
    LogWall.column B (weights H d) k = -value H d (col (-B) k) := by
  rw [← offset_eq]
  simp [LogWall.column,LogWall.offset,col,Finset.sum_neg_distrib]

/-- All guards use the original time and the original interaction matrix.
No rescaling of the logarithmic weights is needed. -/
theorem wall_hypotheses (H : Square) (d : ℝ) (B : Interaction) (r : State) (i : Species)
    (pos : 0 < value H d (unitVec i))
    (others : ∀ j, j ≠ i → value H d (unitVec j) ≤ 0)
    (delta : 0 < value H d r)
    (residual : ∀ j, j ≠ i → value H d (col (-B) j) ≤ 0) :
    0 < weights H d i ∧ (∀ j, i ≠ j → weights H d j ≤ 0) ∧
    0 < LogWall.offset r (weights H d) ∧
    (∀ j, j ≠ i → 0 ≤ LogWall.column B (weights H d) j) := by
  refine ⟨pos,fun j ne => others j ne.symm, (offset_eq H d r).symm ▸ delta,?_⟩
  intro j hj
  rw [column_eq]
  exact neg_nonneg.mpr (residual j hj)

/-- All seven terms of an incidence equation. The final one is the
negative of the right hand side. This is also used on nonphysical faces. -/
def terms (H : Square) (d : ℝ) (X : Square) (z r : State) : Fin 7 → ℝ :=
  Fin.lastCases (-value H d r) (fun j => value H d (col X j) * z j)

theorem incidence (H : Square) (d : ℝ) (X : Square) (z r : State)
    (eq : X *ᵥ z = r) : ∑ k, terms H d X z r k = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [terms,Fin.lastCases_last,Fin.lastCases_castSucc]
  rw [← linear_combination,eq,add_neg_cancel]

theorem face_incidence (H : Square) (d : ℝ) (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (S : Face) :
    let s := fun i => decide (i ∈ S)
    ∑ k, terms H d (basis (-B) s) (coord (-B) r s) r k = 0 :=
  incidence H d _ _ _ (ProfileAUVWBasis.equation (-B) principal r _)

theorem column_incidence (H : Square) (d : ℝ) (B : Interaction) (j : Species) :
    ∑ k, terms H d 1 (col (-B) j) (col (-B) j) k = 0 :=
  incidence H d _ _ _ (one_mulVec _)

/-- A strict sign in either orientation forces the opposite strict sign
at another index. Entries equal to zero can never supply that witness. -/
theorem opposite (t : Fin 7 → ℝ) (zero : ∑ j, t j = 0)
    (d : ℝ) (i : Fin 7) (pos : 0 < d * t i) :
    ∃ j, j ≠ i ∧ d * t j < 0 := by
  by_contra! no
  have rest : 0 ≤ ∑ j ∈ Finset.univ.erase i, d * t j := by
    apply Finset.sum_nonneg
    intro j hj
    exact no j (Finset.mem_erase.mp hj).1
  have total : 0 < ∑ j, d * t j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact add_pos_of_nonneg_of_pos rest pos
  rw [← Finset.mul_sum,zero,mul_zero] at total
  exact total.false

open Lean Elab Command in
run_cmd do
  for decl in #[``determinant, ``linear_combination, ``offset_eq, ``column_eq,
      ``wall_hypotheses, ``incidence, ``face_incidence, ``column_incidence, ``opposite] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallMinors
