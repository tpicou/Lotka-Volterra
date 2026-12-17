import Maths.SixSpeciesClassification.MultiGainSum
import Maths.SixSpeciesClassification.MultiGainWeights
import Maths.SixSpeciesClassification.CondensedReturnMixture
import Maths.SixSpeciesClassification.CondensedGroupBalance
import Maths.SixSpeciesClassification.CondensedRingProduct

/-! A sufficient exclusion test for one realized return record. Different
groups may have multiple outgoing gains. A specific signed class must supply
the record coverage, the indicated partition and the simple-cycle bounds. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)
open MultiGainWeights (gain edge)

theorem multi_gain_excludes {R : Type*} [Fintype R]
    (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r q : State) (d : Record)
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (zero : ∀ s, 0 < v.w s → ∃ w : LocalMixture σ B r d,
      ∀ i, resident s i = true → mixtureRate σ B r w.w i = 0)
    (row : R ↪ Fin 6) (E : R → R → Prop) [DecidableRel E]
    (cycles : ∀ (j : R) (xs : List R), (j :: xs).Nodup →
      gain (edge E (fun t u => (Matrix.of (-B))⁻¹ (σ (row t)) (σ (row u))))
        j (xs ++ [j]) ≤ 1)
    (group : Mask → R) (H : Mask) (fixed : 0 < v.w H)
    (empty : ∀ t s, group s = t → d.contains s → resident s (row t) = false)
    (rates : ∀ t k, k ≠ row t →
      (∀ s, group s = t → d.contains s → resident s k = true) ∨
      (resident H k = true ∧ ∀ s, group s ≠ t → d.contains s → resident s k = true) ∨
      ((∃ u, E t u ∧ row u = k) ∧ ∀ s, group s = t → d.contains s →
        resident s k = true ∨ d.high.testBit (64*k.val+s.val) = true)) :
    False := by
  let A : Matrix (Fin 6) (Fin 6) ℝ := -B
  let C (i j : Fin 6) := A⁻¹ (σ i) (σ j)
  have diag (t : R) : 0 < C (row t) (row t) := by
    have pos : 0 < A.det := principal.1
    have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr pos.ne'
    have hd : 0 < A.adjugate (σ (row t)) (σ (row t)) := by
      rw [PrincipalExtension.adjugate_diag_subtype]
      exact PrincipalRestriction.det_submatrix_pos A principal _ Subtype.val_injective
    rw [adjugate_entry A unit] at hd
    exact pos_of_mul_pos_right hd pos.le
  obtain ⟨p,hp,weight⟩ := MultiGainWeights.exists_on_edges E
    (fun t u => C (row t) (row u)) diag cycles
  obtain ⟨w,aux⟩ := zero H fixed
  let face (s : Mask) := cell ((encode σ).symm s)
  let x (s : Mask) (i : Fin 6) := formalFace B r (face s) (σ i)
  let f (s : Mask) (i : Fin 6) := formalRate B r (face s) (σ i)
  refine MultiGainSum.grouped_excludes row E C diag p hp weight (q ∘ σ) (fun _ => hq _)
    w.w w.nonneg (by rw [w.mass]; exact zero_lt_one) x f
    (fun s _ => equilibrium_balance σ B r q (formalFace B r (face s)) principal eq)
    group ?_ ?_ w.saturated
  · intro t s h hs
    exact formalFace_absent _ _ _ _ (fun a =>
      Bool.false_ne_true ((empty t s h (w.inside _ hs)).symm.trans ((mem_display σ s _).mp a)))
  · intro t k hk
    rcases rates t k hk with inside | ⟨atH,outside⟩ | ⟨edgeHit,nonneg⟩
    · exact Or.inl fun s h hs => w.resident_zero s hs _ (inside s h (w.inside _ hs))
    · exact Or.inr (Or.inl ⟨aux k atH,fun s h hs =>
        w.resident_zero s hs _ (outside s h (w.inside _ hs))⟩)
    · refine Or.inr (Or.inr ⟨edgeHit,?_⟩)
      intro s h hs
      cases hx : resident s k with
      | true => exact (w.resident_zero s hs k hx).ge
      | false =>
        have bit := (nonneg s h (w.inside _ hs)).resolve_left
          (fun a => Bool.false_ne_true (hx.symm.trans a))
        exact ((agree s k hx).1 bit).le

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``MultiGainWeights.exists_potential, ``MultiGainWeights.exists_on_edges,
      ``MultiGainSum.summed_excludes, ``MultiGainSum.grouped_excludes, ``multi_gain_excludes] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns
