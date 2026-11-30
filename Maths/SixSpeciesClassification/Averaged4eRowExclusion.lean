import Maths.SixSpeciesClassification.Averaged4ePlacement
import Maths.SixSpeciesClassification.Averaged4eMeasure
import Maths.SixSpeciesClassification.Averaged4eBoundary
import Maths.SixSpeciesClassification.Averaged4eResidual

namespace Maths.SixSpeciesClassification.Averaged4eRowExclusion
open Maths.Counterexample ProfileACompactFlow ProfileAFormalFaces ProfileAUVWMixtures
open Averaged4eRealization Averaged4eGeometry Averaged4eClauses Averaged4eMeasure MeasureTheory
open ProfileARowCertificates (maskFace)
open InvariantPhysicalMeans (weight)
noncomputable section

private abbrev Ordinary (R : CellRow) (e : Mask) :=
  (∀ s ∈ R.members, s ∈ ([37,39,e,43,58,28,29,60] : List Mask)) ∧
  (37 ∈ R.members ∨ 39 ∈ R.members ∨ e ∈ R.members) ∧
  (28 ∈ R.members ∨ 29 ∈ R.members ∨ 60 ∈ R.members) ∧ 43 ∈ R.members ∧ 58 ∈ R.members

private abbrev Residual (R : CellRow) :=
  (∀ s ∈ R.members, s ∈ ([28,29,53,54,60] : List Mask)) ∧
  53 ∈ R.members ∧ 54 ∈ R.members ∧ (28 ∈ R.members ∨ 60 ∈ R.members) ∧
  (53,3) ∈ R.guards ∧ (54,0) ∈ R.guards ∧
  (28 ∈ R.members → (28,1) ∈ R.guards) ∧ (29 ∈ R.members → (28,1) ∈ R.guards) ∧
  (60 ∈ R.members → (60,1) ∈ R.guards)

set_option synthInstance.maxSize 4096 in
private instance (R : CellRow) (e : Mask) : Decidable (Ordinary R e) := by
  unfold Ordinary
  infer_instance

set_option synthInstance.maxSize 4096 in
private instance (R : CellRow) : Decidable (Residual R) := by
  unfold Residual
  infer_instance

set_option maxRecDepth 100000 in
private theorem atlas_cases : ∀ R ∈ atlas, Ordinary R 45 ∨ Ordinary R 53 ∨ Residual R := by
  decide

private theorem ordinary_cells {B : Interaction} {r U : State}
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U)) (R : CellRow)
    (fit : Averaged4ePlacement.Matches B r (occupied U μ) R)
    (e : Mask) (branch : e = 45 ∨ e = 53) (shape : Ordinary R e) :
    SelectedCells U μ e.val := by
  classical
  obtain ⟨inside,src,term,h43,h58⟩ := shape
  let w := fun s : Mask => weight μ (populations U) (cell s)
  have pos (s : Mask) (h : s ∈ R.members) : 0 < w s :=
    (occupied_iff U μ s).mp ((fit.1 s).mpr h)
  have nonneg (s : Mask) : 0 ≤ w s := InvariantPhysicalMeans.weight_nonnegative _ _ _
  have srcpos : 0 < w 37 + w 39 + w e := by
    rcases src with h | h | h <;> linarith [pos _ h,nonneg 37,nonneg 39,nonneg e]
  have termpos : 0 < w 28 + w 29 + w 60 := by
    rcases term with h | h | h <;> linarith [pos _ h,nonneg 28,nonneg 29,nonneg 60]
  refine ⟨(by rcases branch with rfl | rfl <;> decide),?_,srcpos,termpos,pos 43 h43,pos 58 h58⟩
  intro S outside
  obtain ⟨s,rfl⟩ := cell.surjective S
  refine le_antisymm (le_of_not_gt (fun mass => outside ?_)) (nonneg s)
  have mem := inside s ((fit.1 s).mp ((occupied_iff U μ s).mpr mass))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h <;> subst s <;> simp [family]

/-- A guard-free atlas row belongs to one of the two ordinary source pools. -/
theorem selected_of_unguarded_row {B : Interaction} {r U : State}
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U)) (R : CellRow)
    (member : R ∈ atlas) (unguarded : R.guards.isEmpty = true)
    (fit : Averaged4ePlacement.Matches B r (occupied U μ) R) :
    ∃ extra, SelectedCells U μ extra := by
  rcases atlas_cases R member with h | h | h
  · exact ⟨45,ordinary_cells μ R fit 45 (Or.inl rfl) h⟩
  · exact ⟨53,ordinary_cells μ R fit 53 (Or.inr rfl) h⟩
  · obtain ⟨_,_,_,_,guard,_⟩ := h
    simp [List.isEmpty_iff.mp unguarded] at guard

/-- Both terminals have zero populations of species 1 and 5, the only
nonzero columns in row 1 of the original matrix. -/
private theorem common_terminal_rate {B : Interaction} (hB : Realizes B) (r : State) :
    formalRate B r (cell 29) 1 = formalRate B r (cell 28) 1 := by
  have zero (j : Fin 6) (h : pattern 1 j = 0) : B 1 j = 0 := (hB 1 j).1 h
  have absent (s : Mask) (i : Fin 6) (h : resident s i = false) :
      formalFace B r (cell s) i = 0 :=
    formalFace_absent _ _ _ _ (fun hi => by simpa [h] using (cell_mem s i).mp hi)
  unfold formalRate PositiveEquilibriumNormalization.growth
  apply congrArg (r 1 + ·)
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = 1 ∨ j = 5
  · rcases h with rfl | rfl
    · rw [absent 28 1 (by decide),absent 29 1 (by decide)]
    · rw [absent 28 5 (by decide),absent 29 5 (by decide)]
  · have hz : pattern 1 j = 0 := by fin_cases j <;> first | decide | simp_all
    rw [zero j hz,zero_mul,zero_mul]

private theorem no_residual {B : Interaction} (hB : Realizes B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    {a : Finset Mask} (d : SelectionData B r a) (R : CellRow)
    (fit : Averaged4ePlacement.Matches B r a R) (shape : Residual R) : False := by
  obtain ⟨inside,s53,s54,term,g53,g54,g28,g29,g60⟩ := shape
  let x := fun s : Mask => formalFace B r (cell s)
  have phys (s : Mask) (hs : s ∈ R.members) :
      ProfileARealization.FacePhysical B r s.val (x s) := by
    have mem (i : Fin 6) : i ∈ cell s ↔ ProfileACanonical.present s.val i :=
      by simp [cell,ProfileARowCertificates.maskFace]
    exact ⟨fun i hi => formalFace_absent _ _ _ i (fun h => hi ((mem i).mp h)),
      fun i hi => d.physical s ((fit.1 s).mpr hs) i ((mem i).mpr hi),
      fun i hi => formalFace_resident_of_principal B r (Averaged4ePrincipal.original_principal hB)
        _ i ((mem i).mpr hi)⟩
  have gain (s : Mask) (hs : s ∈ R.members) (endpoint : s = 28 ∨ s = 29 ∨ s = 60) :
      0 < formalRate B r (cell s) 5 := by
    have hz := phys s hs
    have z0 : 0 ≤ x s 0 := by
      by_cases hi : ProfileACanonical.present s.val 0
      · exact (hz.positive _ hi).le
      · rw [hz.absent _ hi]
    have loss : formalRate B r (cell s) 1 ≤ 0 := by
      rcases endpoint with rfl | rfl | rfl
      · exact fit.2 (28,1) (g28 hs)
      · rw [common_terminal_rate hB r]
        exact fit.2 (28,1) (g29 hs)
      · exact fit.2 (60,1) (g60 hs)
    apply residual_terminal_gain hB r q (x 53) (x 54) (x s) hq heq (phys _ s53) (phys _ s54)
      z0 (hz.absent 1 _) (hz.positive 3 _) (hz.resident 2 _) (hz.resident 3 _) (hz.resident 4 _)
      (fit.2 (53,3) g53) (fit.2 (54,0) g54) loss
    all_goals rcases endpoint with rfl | rfl | rfl <;> decide
  obtain ⟨s,hs,pos⟩ : ∃ s ∈ a, 0 < formalRate B r (cell s) 5 := by
    rcases term with h | h
    · exact ⟨28,(fit.1 _).mpr h,gain _ h (Or.inl rfl)⟩
    · exact ⟨60,(fit.1 _).mpr h,gain _ h (Or.inr (Or.inr rfl))⟩
  obtain ⟨t,ht,loss⟩ := d.compensate s hs 5 pos
  have ht' := (fit.1 t).mp ht
  have types := inside t ht'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at types
  rcases types with h | h | h | h | h <;> subst t
  · exact (not_lt_of_ge (gain _ ht' (Or.inl rfl)).le) loss
  · exact (not_lt_of_ge (gain _ ht' (Or.inr (Or.inl rfl))).le) loss
  · exact loss.ne ((phys _ ht').resident 5 (by decide))
  · exact loss.ne ((phys _ ht').resident 5 (by decide))
  · exact (not_lt_of_ge (gain _ ht' (Or.inr (Or.inr rfl))).le) loss

theorem selected_of_row {B : Interaction} (hB : Realizes B) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U)) (d : SelectionData B r (occupied U μ))
    (R : CellRow) (member : R ∈ atlas) (fit : Averaged4ePlacement.Matches B r (occupied U μ) R) :
    ∃ extra, SelectedCells U μ extra := by
  rcases atlas_cases R member with h | h | h
  · exact ⟨45,ordinary_cells μ R fit 45 (Or.inl rfl) h⟩
  · exact ⟨53,ordinary_cells μ R fit 53 (Or.inr rfl) h⟩
  · exact False.elim (no_residual hB r q hq heq d R fit h)

end
end Maths.SixSpeciesClassification.Averaged4eRowExclusion
