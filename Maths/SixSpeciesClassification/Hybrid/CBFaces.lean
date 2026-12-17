import Maths.SixSpeciesClassification.Hybrid.CBRaw

/-! The C-to-B scalar equations at every weighted formal face. The
same weights, populations and species order serve all six means.
Only occupied masks require physical signs or resident zero rates. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB
open Maths.Counterexample CondensedReturns ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes)
open Joint60Support (Species)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

structure FaceLaw (pt : Raw.Point) (p : ExtraBE.Parameters) (t : ℝ)
    (w : Mask → ℝ) (x : Mask → Pop) (P : Mask → Fin 6 → Prop) : Prop where
  tn : 0 ≤ t
  e_zero : p.e = 0
  o_zero : p.o = 0
  nn : ∀ s, 0 ≤ w s
  occupied : ∃ s, 0 < w s
  live : ∀ s, 0 < w s → ∀ i, resident s (Raw.index pt i) = true →
    0 < x s i ∧ ExtraCB.growth p t (x s) i = 0
  off : ∀ s, 0 < w s → ∀ i, resident s (Raw.index pt i) = false → x s i = 0
  flags : ∀ s, 0 < w s → ∀ i, P s (Raw.index pt i) ↔ 0 < ExtraCB.growth p t (x s) i
  mean : ∀ i, (∑ s, w s * ExtraCB.growth p t (x s) i) ≤ 0

variable {pt : Raw.Point} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}

def facePop (pt : Raw.Point) (σ : Equiv.Perm (Fin 6)) (Q : Interaction) (r : State)
    (s : Mask) : Pop :=
  fun i => Joint60Faces.population σ Q r s (Raw.index pt i)

theorem scaled_face (h : Realizes (Raw.key pt).1 (Raw.key pt).2 (relabel σ Q))
    (r : State) (s : Mask) (i : Species) :
    formalRate Q r (FamilyFaceGeometry.cell ((encode σ).symm s)) (σ (Raw.index pt i)) =
      Raw.speed pt (relabel σ Q) i *
        ExtraCB.growth (Raw.params h (r ∘ σ)) (Raw.t h) (facePop pt σ Q r s) i :=
  (Joint60Faces.growth σ Q r s (Raw.index pt i)).symm.trans
    (Raw.scaled h (r ∘ σ) (Joint60Faces.population σ Q r s) i)

theorem normalized_law (h : Realizes (Raw.key pt).1 (Raw.key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) :
    FaceLaw pt (Raw.params h (r ∘ σ)) (Raw.t h) v.w (facePop pt σ Q r) (positive σ Q r) where
  tn := Raw.t_nonneg h
  e_zero := Raw.e_zero h (r ∘ σ)
  o_zero := Raw.o_zero h (r ∘ σ)
  nn := v.nonneg
  occupied := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
    (by rw [v.mass]; exact zero_lt_one)
  live := by
    intro s hs i inside
    have mem := mem_display σ s (Raw.index pt i)
    have eq := v.resident_zero s hs (Raw.index pt i) inside
    rw [scaled_face h r s i] at eq
    exact ⟨v.physical s hs (σ (Raw.index pt i)) (mem.mpr inside),
      (mul_eq_zero.mp eq).resolve_left (Raw.speed_pos h i).ne'⟩
  off := by
    intro s _ i outside
    have mem := mem_display σ s (Raw.index pt i)
    exact formalFace_absent _ _ _ _ (mt mem.mp (Bool.eq_false_iff.mp outside))
  flags := by
    intro s _ i
    unfold positive
    rw [scaled_face h r s i]
    constructor
    · intro pos
      apply lt_of_mul_lt_mul_left _ (Raw.speed_pos h i).le
      rw [mul_zero]
      exact pos
    · exact mul_pos (Raw.speed_pos h i)
  mean := by
    intro i
    have bound := v.saturated (Raw.index pt i)
    unfold mixtureRate at bound
    apply le_of_mul_le_mul_left _ (Raw.speed_pos h i)
    rw [mul_zero, Finset.mul_sum]
    refine le_trans ?_ bound
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro s _
    rw [scaled_face h r s i]
    ring

theorem face_law (h : Realizes (Raw.key pt).1 (Raw.key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) :
    ∃ p t x, FaceLaw pt p t v.w x (positive σ Q r) :=
  ⟨Raw.params h (r ∘ σ), Raw.t h, facePop pt σ Q r, normalized_law h v⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``scaled_face, ``normalized_law, ``face_law] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraCB
