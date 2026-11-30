import Maths.SixSpeciesClassification.DistinctReduction
import Maths.SixSpeciesClassification.DistinctPooledFaces

namespace Maths.SixSpeciesClassification.DistinctPooledMeasure
open Maths.Counterexample DistinctRealization ProfileAFormalFaces ProfileACompactFlow
open BulkDistinct (Parameters matrix intrinsic Positives Present growth_eq_perCapita FacePhysical coreFaces pooled_faces_exclusion)
open FamilyFaceGeometry (cell cell_mem)
open ProfileAUVWMixtures (Mask)
open InvariantPhysicalMeans (faceMean weight)
open Averaged4eMeasure (occupied occupied_iff)
open Set MeasureTheory DistinctClauses
noncomputable section

private def extras : List Mask := [29,54,58]

private theorem paired (z : Parameters) (hz : Positives z)
    (x : Mask → State) (hx : ∀ s, x s = formalFace (matrix z) (intrinsic z) (cell s))
    (res : ∀ s i, Present s.val i → BulkDistinct.growth z (x s) i = 0) :
    ∀ j : Fin 6, j ≠ 0 → x 27 j = x 26 j := by
  let y : State := Function.update (x 27) 0 0
  have e : y = x 26 := by
    rw [hx 26]
    apply formalFace_unique_of_principal _ _ (DistinctPrincipal.displayed_principal z hz)
    · intro i hi
      by_cases zero : i = 0
      · subst i; simp [y]
      · rw [show y i = x 27 i by simp [y,zero],hx]
        apply formalFace_absent
        exact (by decide : ∀ j : Fin 6, j ≠ 0 → j ∉ cell 26 → j ∉ cell 27) i zero hi
    · intro i hi
      have eq := res 27 i ((by decide : ∀ j : Fin 6, j ∈ cell 26 → Present 27 j) i hi)
      apply (growth_eq_perCapita z y i).symm.trans
      rcases (by decide : ∀ j : Fin 6, j ∈ cell 26 → j = 1 ∨ j = 3 ∨ j = 4) i hi with rfl | rfl | rfl <;>
        simpa [y,BulkDistinct.growth,Function.update] using eq
  intro j hj
  simpa [y,hj] using congrFun e j

/-- Each residual row of the finite placement certificate forces a positive
integrated invasion rate for the original invariant probability. -/
theorem residual_positive {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (members : List Mask) (row : members ∈ residuals)
    (fit : DistinctReduction.Matches (B := B) r (occupied U μ) ⟨members,gainsFor members⟩) :
    ∃ i, 0 < ∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U)) := by
  classical
  by_contra! sat
  let z := params B q
  let x (s : Mask) := formalFace (matrix z) (intrinsic z) (cell s)
  let w (s : Mask) := weight μ (populations U) (cell s)
  have hz := (normalized_representation hB q hq).1
  obtain ⟨nn,_,phys,decomp⟩ := invariant_physical_decomposition B r U model μ inv
  have hw (s : Mask) : 0 ≤ w s := nn _
  have mem (s : Mask) : 0 < w s ↔ s ∈ members := (occupied_iff U μ s).symm.trans (fit.1 s)
  have present (s : Mask) (i : Fin 6) : i ∈ cell s ↔ Present s.val i := cell_mem s i
  have mean (s : Mask) (h : 0 < w s) :
      faceMean μ (populations U) (cell s) = formalFace B r (cell s) :=
    formalFace_unique_of_principal _ _ (DistinctPrincipal.original_principal hB) _ _
      (phys _ h).2 (fun i hi => ((phys _ h).1 i hi).2)
  have absent (s : Mask) (i : Fin 6) (hi : ¬Present s.val i) : x s i = 0 :=
    formalFace_absent _ _ _ i (fun h => hi ((present s i).mp h))
  have res (s : Mask) (i : Fin 6) (hi : Present s.val i) : BulkDistinct.growth z (x s) i = 0 :=
    (growth_eq_perCapita z _ i).trans (formalFace_resident_of_principal _ _
      (DistinctPrincipal.displayed_principal z hz) _ i ((present s i).mpr hi))
  have face (s : Mask) (h : 0 < w s) : FacePhysical z s.val (x s) := by
    refine ⟨absent s,?_,res s⟩
    intro i hi
    have pos := ((phys _ h).1 i ((present s i).mpr hi)).1
    rw [mean s h] at pos
    rw [show x s = _ from (DistinctGeometry.normalized_formal hB r q hq heq s).symm]
    exact (PositiveEquilibriumNormalization.coordinates_positive_iff _ _ hq _).mpr pos
  have rate (s : Mask) (i : Fin 6) : formalRate B r (cell s) i =
      PositiveEquilibriumNormalization.speed B q i * BulkDistinct.growth z (x s) i :=
    (DistinctGeometry.normalized_formalRate hB r q hq heq s i).trans
      (congrArg _ (growth_eq_perCapita z _ i).symm)
  have speed := PositiveEquilibriumNormalization.speed_positive B q (diagonal_negative hB) hq
  have gain (s : Mask) (i : Fin 6) (h : (s,i) ∈ gainsFor members) : 0 < BulkDistinct.growth z (x s) i := by
    have pos := fit.2 (s,i) h
    rw [rate] at pos
    exact (mul_pos_iff_of_pos_left (speed i)).mp pos
  have info : ∀ l ∈ residuals, ((26 : Mask) ∈ l ∨ 27 ∈ l) ∧ 28 ∈ l ∧ 37 ∈ l ∧
      (50 ∈ l ∨ 51 ∈ l) ∧ ∀ s ∈ l, s ∈ coreFaces ++ extras := by decide
  obtain ⟨a,b,c,f,sub⟩ := info members row
  have sumPos (s t : Mask) (h : s ∈ members ∨ t ∈ members) : 0 < w s + w t := by
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg ((mem s).mpr h) (hw t)
    · exact add_pos_of_nonneg_of_pos (hw s) ((mem t).mpr h)
  have pair := paired z hz x (fun _ => rfl) res
  have A : FacePhysical z 26 (x 26) := by
    rcases a with h | h
    · exact face 26 ((mem 26).mpr h)
    refine ⟨absent 26,?_,res 26⟩
    intro i hi
    have rel : ∀ j : Fin 6, Present 26 j → j ≠ 0 ∧ Present 27 j := by decide
    rw [← pair i (rel i hi).1]
    exact (face 27 ((mem 27).mpr h)).positive i (rel i hi).2
  apply pooled_faces_exclusion z hz x w hw (sumPos _ _ a) ((mem _).mpr b) ((mem _).mpr c)
    (sumPos _ _ f) face res A pair (gain 26 5 (by simp [gainsFor]))
    (fun h => gain 50 2 (by simp [gainsFor,(mem 50).mp h]))
    (fun h => gain 51 2 (by simp [gainsFor,(mem 51).mp h]))
  intro i
  let term (s : Mask) := w s * BulkDistinct.growth z (x s) i
  have htotal : (∑ s, term s) ≤ 0 := by
    apply (mul_le_mul_iff_right₀ (speed i)).mp
    rw [mul_zero,Finset.mul_sum]
    have le := sat i
    rw [decomp,← Equiv.sum_comp cell] at le
    convert le using 1
    apply Finset.sum_congr rfl
    intro s _
    rcases (hw s).eq_or_lt with h | h
    · change _ * (w s * _) = w s * _
      simp [← h]
    · rw [mean s h]
      change _ * (w s * _) = w s * formalRate B r (cell s) i
      rw [rate]; ring
  have discard (s : Mask) (outside : s ∉ coreFaces) : 0 ≤ term s := by
    rcases (hw s).eq_or_lt with h | h
    · simp [term,← h]
    apply mul_nonneg (hw s)
    by_cases hi : Present s.val i
    · rw [res s i hi]
    have e : s ∈ extras := (List.mem_append.mp (sub s ((mem s).mp h))).resolve_left outside
    have guards : ∀ s ∈ extras, ∀ j : Fin 6, ¬Present s.val j →
        (s,j) ∈ ([(29,1),(29,5),(50,2),(51,2),(54,0),(54,3),(58,0),(58,2)] : List (Mask × Fin 6)) := by decide
    exact (gain s i (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨guards s e i hi,decide_eq_true ((mem s).mp h)⟩))).le
  have hs : ∑ s ∈ coreFaces.toFinset, term s ≤ 0 := le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ hs => discard s (by simpa using hs))) htotal
  simpa (disch := decide) only [coreFaces,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.toFinset_cons,List.toFinset_nil,Finset.sum_insert,Finset.sum_empty,term] using hs
end
end Maths.SixSpeciesClassification.DistinctPooledMeasure
