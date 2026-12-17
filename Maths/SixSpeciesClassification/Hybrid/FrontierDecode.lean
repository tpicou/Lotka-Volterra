import Maths.SixSpeciesClassification.Hybrid.FrontierRows

/-! Transport the entire weighted sum, including faces of zero weight.
Feasibility is used only for occupied faces. The coordinate map is checked on each mask. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalRate formalFace_absent formalRate_resident_of_principal)

noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option Elab.async false

private theorem slot_mem (pt : Point) (m : ℕ) (hm : m ∈ Frontier30.masks) :
    ∀ i : Species, label pt i ∈ slot pt m ↔ m.testBit i.val = true := by
  simp only [Frontier30.masks, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases pt <;> decide +kernel

private theorem list_sum (pt : Point) (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (support : ∀ S, 0 < w S → S ∈ group pt) (f : Face → ℝ) :
    ∑ S, w S*f S = Frontier30.total (fun m => w (slot pt m)*f (slot pt m)) := by
  have h : ∑ S ∈ group pt, w S*f S = ∑ S, w S*f S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [le_antisymm (not_lt.mp fun hp => hS (support S hp)) (nn S), zero_mul]
  rw [← h, group,
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_insert (by cases pt <;> decide +kernel),
    Finset.sum_singleton, Frontier30.total, Frontier30.lowerTotal]
  simp only [add_assoc]

theorem normalized (pt : Point) {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (mass : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → ∀ i ∈ S, 0 < formalFace B r S i)
    (support : ∀ S, 0 < w S → S ∈ group pt)
    (mean : ∀ i, (∑ S, w S * formalRate B r S i) ≤ 0) :
    ∃ p v x, Frontier30.Faces p v x := by
  obtain ⟨p,scaled⟩ := model pt diag fit hq eq
  let v (m : ℕ) := w (slot pt m)
  let x (m : ℕ) := population pt B r q (slot pt m)
  have scale (m : ℕ) (i : Species) : Frontier30.growth p (x m) i =
      formalRate B r (slot pt m) (label pt i) / speed B q (label pt i) :=
    scaled (slot pt m) i
  refine ⟨p,v,x,fun m _ => nn _,?_,?_,?_,?_,?_⟩
  · have h := list_sum pt w nn support (fun _ => 1)
    simp only [mul_one,mass] at h
    exact h ▸ (zero_lt_one : (0:ℝ) < 1)
  · intro m hm i hi
    have ho : label pt i ∉ slot pt m := fun h => Bool.false_ne_true (hi.symm.trans ((slot_mem pt m hm i).mp h))
    dsimp only [x,population]
    rw [formalFace_absent B r _ _ ho,zero_div]
  · intro m hm i hi
    have hr := (slot_mem pt m hm i).mpr hi
    rw [scale,formalRate_resident_of_principal B r principal _ _ hr,zero_div]
  · intro m hm hit i hi
    exact div_pos (physical _ hit _ ((slot_mem pt m hm i).mpr hi)) (hq _)
  · intro i
    have hp : 0 < speed B q (label pt i) :=
      mul_pos (neg_pos.mpr (diag (label pt i))) (hq (label pt i))
    have h := div_nonpos_of_nonpos_of_nonneg (mean (label pt i)) hp.le
    rw [list_sum pt w nn support (fun S => formalRate B r S (label pt i))] at h
    simp only [Frontier30.total,Frontier30.lowerTotal,scale,v,← mul_div_assoc,← add_div]
    exact h

open Lean Elab Command in
run_cmd do
  for decl in #[``normalized] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident
