import Maths.SixSpeciesClassification.GroupedDual
import Maths.SixSpeciesClassification.MultiGainApplication

/-! Connect the row-choice inequality to the local mixtures obtained from
a failing flow. The partition and coefficient tests are explicit inputs.
No particular list of signed patterns is assumed to meet them. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)

/-- Two absent species can be used simultaneously. The chosen multipliers
match both source coefficients, with an explicit expression on every other
column of the inverse. -/
theorem paired_multipliers (a b c d p q : ℝ) (det : 0 < a*d-b*c)
    (left : c*q < d*p) (right : b*p < a*q) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u*a + v*c = p ∧ u*b + v*d = q ∧
      ∀ x y : ℝ, u*x + v*y = (p*(d*x-b*y) + q*(a*y-c*x))/(a*d-b*c) := by
  refine ⟨(d*p-c*q)/(a*d-b*c),(a*q-b*p)/(a*d-b*c),
    div_pos (sub_pos.mpr left) det,div_pos (sub_pos.mpr right) det,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff det.ne']
    ring
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff det.ne']
    ring
  · intro x y
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    congr 1
    ring

/-- Compare the combined coefficients with the common weights. The rate
may also cancel by residency, or by its zero mean for the selected law. -/
def DualCover {G : Type*} (d : Record) (group : Mask → G) (H : Mask)
    (C : Fin 6 → Fin 6 → ℝ) (p : Fin 6 → ℝ) (u : G → Fin 6 → ℝ) : Prop :=
  (∀ g i, 0 ≤ u g i) ∧ (∀ g, ∃ i, 0 < u g i) ∧
  (∀ s i, d.contains s → 0 < u (group s) i → resident s i = false) ∧
  ∀ g k,
    (resident H k = true ∧ ∀ s, group s ≠ g → d.contains s → resident s k = true) ∨
    ∀ s, group s = g → d.contains s →
      resident s k = true ∨ (∑ i, u g i * C i k) = p k ∨
      (d.high.testBit (64*k.val+s.val) = true ∧ (∑ i, u g i * C i k) ≤ p k) ∨
      (d.low.testBit (64*k.val+s.val) = true ∧ p k ≤ ∑ i, u g i * C i k)

/-- A row-choice test supplies the common weights before choosing
the local multipliers. One occupation law supplies all the grouped sums. -/
theorem row_choice_excludes {G : Type*} [Fintype G]
    {S : Fin 6 → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r q : State) (d : Record)
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (zero : ∀ s, 0 < v.w s → ∃ w : LocalMixture σ B r d,
      ∀ i, resident s i = true → mixtureRate σ B r w.w i = 0)
    (group : Mask → G) (H : Mask) (fixed : 0 < v.w H)
    (a : (i : Fin 6) → S i → Fin 6 → ℝ)
    (off : ∀ i t j, i ≠ j → a i t j ≤ 0)
    (choices : ∀ τ : ∀ i, S i, PrincipalGrowth.PrincipalPositive 6 (fun i j => a i (τ i) j))
    (build : ∀ p : Fin 6 → ℝ, (∀ i, 0 < p i) → (∀ i t, 1 ≤ ∑ j, a i t j * p j) →
      ∃ u, DualCover d group H (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j)) p u) :
    False := by
  obtain ⟨p,hp,choice⟩ := RowChoiceWeights.common_weights (n := 5) a off choices
  obtain ⟨u,hu,nonzero,empty,cover⟩ := build p hp choice
  obtain ⟨w,aux⟩ := zero H fixed
  let face (s : Mask) := cell ((encode σ).symm s)
  let x (s : Mask) (i : Fin 6) := formalFace B r (face s) (σ i)
  let f (s : Mask) (i : Fin 6) := formalRate B r (face s) (σ i)
  refine grouped_dual_excludes (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j)) (q ∘ σ)
    (fun _ => hq _) w.w w.nonneg (by rw [w.mass]; exact zero_lt_one) x f
    (fun s _ => equilibrium_balance σ B r q (formalFace B r (face s)) principal eq)
    group p (fun i => (hp i).le) u hu nonzero ?_ ?_ w.saturated
  · intro s i hs hi
    exact formalFace_absent _ _ _ _ (fun b =>
      Bool.false_ne_true ((empty s i (w.inside _ hs) hi).symm.trans ((mem_display σ s _).mp b)))
  · intro g k
    rcases cover g k with ⟨atH,outside⟩ | inside
    · exact Or.inr ⟨aux k atH,fun s h hs => w.resident_zero s hs _ (outside s h (w.inside _ hs))⟩
    left
    intro s h hs
    by_cases residentHere : resident s k = true
    · have hit : f s k = 0 := w.resident_zero s hs _ residentHere
      rw [hit,mul_zero,mul_zero]
    have missing := Bool.eq_false_iff.mpr residentHere
    rcases (inside s h (w.inside _ hs)).resolve_left residentHere with exactMatch | ⟨bit,cmp⟩ | ⟨bit,cmp⟩
    · rw [exactMatch]
    · exact mul_le_mul_of_nonneg_right cmp ((agree s k missing).1 bit).le
    · exact mul_le_mul_of_nonpos_right cmp (le_of_not_gt ((agree s k missing).2 bit))

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``RowChoiceWeights.reflects_nonnegative, ``RowChoiceWeights.common_weights,
      ``paired_multipliers, ``grouped_dual_excludes, ``row_choice_excludes] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns
