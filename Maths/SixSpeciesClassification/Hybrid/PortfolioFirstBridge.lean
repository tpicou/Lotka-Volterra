import Maths.SixSpeciesClassification.Hybrid.PortfolioFirstData

/-! For point 2028 the first four groups are contained in one eight-face set.
This bridge retains the original weights and multiplies each face's residual
and normalized growth by that weight. A zero weight gives the zero piece. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFirstResident

open Maths.Counterexample
open PortfolioFourResident
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def group : Finset Face :=
  {maskFace 6, maskFace 22, maskFace 38, maskFace 37,
   maskFace 44, maskFace 48, maskFace 49, maskFace 52}

private theorem scale_rows {t : Gains} {x z : State} (h : Equations t x z) (u : ℝ) :
    Equations t (fun i => u*x i) (fun i => u*z i) := by
  constructor
  · rw [h.r0]
    ring
  · rw [h.r1]
    ring
  · rw [h.r2]
    ring
  · rw [h.r3]
    ring
  · rw [h.r4]
    ring
  · rw [h.r5]
    ring

private theorem list_sum (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (support : ∀ S, 0 < w S → S ∈ group) (f : Face → ℝ) :
    ∑ S, w S*f S =
      w (maskFace 6)*f (maskFace 6) + w (maskFace 22)*f (maskFace 22) +
      w (maskFace 38)*f (maskFace 38) + w (maskFace 37)*f (maskFace 37) +
      w (maskFace 44)*f (maskFace 44) + w (maskFace 48)*f (maskFace 48) +
      w (maskFace 49)*f (maskFace 49) + w (maskFace 52)*f (maskFace 52) := by
  have h : ∑ S ∈ group, w S*f S = ∑ S, w S*f S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [le_antisymm (not_lt.mp fun hp => hS (support S hp)) (nn S), zero_mul]
  rw [← h, group, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  simp only [add_assoc]

/-- A hypothetical law on the eight faces gives exactly the scalar system.
Principal positivity supplies the resident equations even on unused faces. -/
theorem system_of_law {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (0x7e51e2104,0x540140100) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (support : ∀ S, 0 < w S → S ∈ group)
    (mean : ∀ i, (∑ S, w S * rate B r S i) ≤ 0) :
    ∃ t : Gains, Nonneg t ∧ Nonempty (PortfolioFirst.System t q) := by
  obtain ⟨t,hn,rows⟩ := normalized diag fit eq
  let piece (S : Face) : PortfolioFirst.Piece t :=
    { w := w S
      x := fun i => w S * (q - formalFace B r S) i
      z := fun i => w S * rho B r S i
      nn := nn S
      zero := by
        intro h i
        rw [h, zero_mul]
      eq := scale_rows (rows S) (w S) }
  have absent (S : Face) (i : Species) (hi : i ∉ S) :
      (piece S).x i = (piece S).w * q i := by
    change w S * (q - formalFace B r S) i = w S * q i
    rw [Pi.sub_apply, formalFace_absent B r S i hi, sub_zero]
  have resident (S : Face) (i : Species) (hi : i ∈ S) : (piece S).z i = 0 := by
    have h : rate B r S i = 0 := formalRate_resident_of_principal B r principal S i hi
    change w S * rho B r S i = 0
    rw [rho, h, zero_div, mul_zero]
  refine ⟨t, hn, ⟨⟨piece (maskFace 6), piece (maskFace 22), piece (maskFace 38),
    piece (maskFace 37), piece (maskFace 44), piece (maskFace 48), piece (maskFace 49),
    piece (maskFace 52), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact ⟨absent (maskFace 6) 0 (by decide +kernel), resident (maskFace 6) 1 (by decide +kernel),
      resident (maskFace 6) 2 (by decide +kernel), absent (maskFace 6) 3 (by decide +kernel),
      absent (maskFace 6) 4 (by decide +kernel), absent (maskFace 6) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 22) 0 (by decide +kernel), resident (maskFace 22) 1 (by decide +kernel),
      resident (maskFace 22) 2 (by decide +kernel), absent (maskFace 22) 3 (by decide +kernel),
      resident (maskFace 22) 4 (by decide +kernel), absent (maskFace 22) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 38) 0 (by decide +kernel), resident (maskFace 38) 1 (by decide +kernel),
      resident (maskFace 38) 2 (by decide +kernel), absent (maskFace 38) 3 (by decide +kernel),
      absent (maskFace 38) 4 (by decide +kernel), resident (maskFace 38) 5 (by decide +kernel)⟩
  · exact ⟨resident (maskFace 37) 0 (by decide +kernel), absent (maskFace 37) 1 (by decide +kernel),
      resident (maskFace 37) 2 (by decide +kernel), absent (maskFace 37) 3 (by decide +kernel),
      absent (maskFace 37) 4 (by decide +kernel), resident (maskFace 37) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 44) 0 (by decide +kernel), absent (maskFace 44) 1 (by decide +kernel),
      resident (maskFace 44) 2 (by decide +kernel), resident (maskFace 44) 3 (by decide +kernel),
      absent (maskFace 44) 4 (by decide +kernel), resident (maskFace 44) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 48) 0 (by decide +kernel), absent (maskFace 48) 1 (by decide +kernel),
      absent (maskFace 48) 2 (by decide +kernel), absent (maskFace 48) 3 (by decide +kernel),
      resident (maskFace 48) 4 (by decide +kernel), resident (maskFace 48) 5 (by decide +kernel)⟩
  · exact ⟨resident (maskFace 49) 0 (by decide +kernel), absent (maskFace 49) 1 (by decide +kernel),
      absent (maskFace 49) 2 (by decide +kernel), absent (maskFace 49) 3 (by decide +kernel),
      resident (maskFace 49) 4 (by decide +kernel), resident (maskFace 49) 5 (by decide +kernel)⟩
  · exact ⟨absent (maskFace 52) 0 (by decide +kernel), absent (maskFace 52) 1 (by decide +kernel),
      resident (maskFace 52) 2 (by decide +kernel), absent (maskFace 52) 3 (by decide +kernel),
      resident (maskFace 52) 4 (by decide +kernel), resident (maskFace 52) 5 (by decide +kernel)⟩
  · have h := list_sum w nn support (fun _ => 1)
    simp only [mul_one, total] at h
    exact h.symm
  · intro i
    have h : ∑ S, w S * rho B r S i ≤ 0 := by
      simp only [rho, ← mul_div_assoc, ← Finset.sum_div]
      exact div_nonpos_of_nonpos_of_nonneg (mean i) (neg_pos.mpr (diag i)).le
    rw [list_sum w nn support (fun S => rho B r S i)] at h
    exact h

open Lean Elab Command in
run_cmd do
  for decl in #[``system_of_law] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioFirstResident
