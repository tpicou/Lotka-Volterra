import Maths.SixSpeciesClassification.TwoLossRatios
import Maths.SixSpeciesClassification.TwoLossReindex
import Maths.SixSpeciesClassification.TwoLossWeights

/-! Apply a checked template to any principal-positive realization of a
signed subpattern. A single potential controls the nine ordinary gains
and the joint gain after the two principal deletions. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open Matrix PrincipalGrowth
noncomputable section

variable {a b : Nat} {x : Nat → ℝ}

set_option maxHeartbeats 1000000 in
theorem template_majorants (good : clean a b) (hx : ∀ i, 0 ≤ x i)
    (principal : PrincipalPositive 6 (templateMatrix a b x)) :
    Majorants (factors a b) x (ordinary (templateMatrix a b x))
      (beta (templateMatrix a b x)) (gamma (templateMatrix a b x)) := by
  let M := templateMatrix a b x
  let f := factors a b
  obtain ⟨n0,n1,n2,n3,nk⟩ := good
  have d0 : M.adjugate 0 0 = ev x f.a0 :=
    Expansion.diagonal (a := a) (b := b) (i := 0) x rfl n0
  have d1 : M.adjugate 1 1 = ev x f.a1 :=
    Expansion.diagonal (a := a) (b := b) (i := 1) x rfl n1
  have d2 : M.adjugate 2 2 = ev x f.a2 :=
    Expansion.diagonal (a := a) (b := b) (i := 2) x rfl n2
  have d3 : M.adjugate 3 3 = ev x f.a3 :=
    Expansion.diagonal (a := a) (b := b) (i := 3) x rfl n3
  have dk : deletePair M 0 3 = ev x f.k :=
    Expansion.pair (a := a) (b := b) (i := 0) (j := 3) x
      ((3 : Fin 6).succAbove ∘ (0 : Fin 5).succAbove)
      (by decide +kernel) (by decide +kernel) rfl nk
  have det := det_pos M principal
  have unit := isUnit_iff_ne_zero.mpr det.ne'
  have diag (i : Fin 6) {y : ℝ} (h : M.adjugate i i = y) : 0 < y := by
    rw [← h,adjugate_entry M unit]
    exact mul_pos det (diag_pos M principal i)
  have pos : 0 < ev x f.k := dk ▸ deletePair_pos M principal 0 3
  change Majorants f x (ordinary M) (beta M) (gamma M)
  refine ⟨diag 0 d0,diag 1 d1,diag 2 d2,diag 3 d3,pos,
    ordinary_bound principal 0 1 d0 ?_ (ev_nonneg hx f.e01),
    ordinary_bound principal 0 2 d0 ?_ (ev_nonneg hx f.e02),
    ordinary_bound principal 0 3 d0 ?_ (ev_nonneg hx f.e03),
    ordinary_bound principal 1 2 d1 ?_ (ev_nonneg hx f.e12),
    ordinary_bound principal 1 3 d1 ?_ (ev_nonneg hx f.e13),
    ordinary_bound principal 2 0 d2 ?_ (ev_nonneg hx f.e20),
    ordinary_bound principal 2 3 d2 ?_ (ev_nonneg hx f.e23),
    ordinary_bound principal 3 0 d3 ?_ (ev_nonneg hx f.e30),
    ordinary_bound principal 3 1 d3 ?_ (ev_nonneg hx f.e31),?_,?_⟩
  · exact Expansion.upper (a := a) (b := b) (i := 0) (j := 1) x hx rfl
  · exact Expansion.upper (a := a) (b := b) (i := 0) (j := 2) x hx rfl
  · exact Expansion.upper (a := a) (b := b) (i := 0) (j := 3) x hx rfl
  · exact Expansion.upper (a := a) (b := b) (i := 1) (j := 2) x hx rfl
  · exact Expansion.upper (a := a) (b := b) (i := 1) (j := 3) x hx rfl
  · exact Expansion.upper (a := a) (b := b) (i := 2) (j := 0) x hx rfl
  · exact Expansion.upper (a := a) (b := b) (i := 2) (j := 3) x hx rfl
  · exact Expansion.upper (a := a) (b := b) (i := 3) (j := 0) x hx rfl
  · exact Expansion.upper (a := a) (b := b) (i := 3) (j := 1) x hx rfl
  · rw [beta,deletedGain,dk]
    exact div_le_div_of_nonneg_right (max_le (deleted_upper a b hx 3 0 1)
      (ev_nonneg hx f.u)) pos.le
  · rw [gamma,deletedGain,deletePair_swap M unit (by decide : (0 : Fin 6) ≠ 3),dk]
    exact div_le_div_of_nonneg_right (max_le (deleted_upper a b hx 0 2 0)
      (ev_nonneg hx f.v)) pos.le

theorem Valid.bounds (valid : Valid a b) (M : Square 6)
    (signs : WeakSigns a b M) (principal : PrincipalPositive 6 M) :
    Bounds (ordinary M) (beta M) (gamma M) := by
  obtain ⟨x,hx,rfl⟩ := signs.as_template
  exact (valid.2 x hx (positive_slots hx principal)).bounds
    (template_majorants valid.1 hx principal)
    (fun _ _ _ => div_nonneg (le_max_right _ _) (diag_pos _ principal _).le)
    (deletedGain_nonneg _ principal 0 3 1 (by decide) (by decide))
    (deletedGain_nonneg _ principal 3 0 1 (by decide) (by decide))

/-- Ordinary edges permit ties. The joint comparison has strict slack. -/
theorem Valid.potential (valid : Valid a b) (M : Square 6)
    (signs : WeakSigns a b M) (principal : PrincipalPositive 6 M) :
    ∃ p : Fin 4 → ℝ, (∀ i, 0 < p i) ∧ p 1 = 1 ∧
      (∀ i j, E i j → p i * ordinary M i j ≤ p j) ∧ beta M * p 0 + gamma M * p 3 < p 1 :=
  positive_potential (valid.bounds M signs principal)
    (fun _ _ _ => div_nonneg (le_max_right _ _) (diag_pos M principal _).le)
    (deletedGain_nonneg M principal 0 3 1 (by decide) (by decide))
    (deletedGain_nonneg M principal 3 0 1 (by decide) (by decide))

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``deleted_adjugate_succAbove, ``template_majorants, ``Valid.bounds, ``Valid.potential] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
