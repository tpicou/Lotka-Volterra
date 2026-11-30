import Maths.SixSpeciesClassification.DistinctFacetCertificate
import Maths.SixSpeciesClassification.ResidentFacetInduction
import Maths.SixSpeciesClassification.DistinctPlacementCertificate
import Maths.SixSpeciesClassification.DistinctBoundary
import Maths.SixSpeciesClassification.Averaged4eMeasure
import Maths.SixSpeciesClassification.FamilyFacePlacement
import Maths.SixSpeciesClassification.DistinctCensus

namespace Maths.SixSpeciesClassification.DistinctReduction
open Maths.Counterexample DistinctRealization DistinctClauses ProfileAUVWMixtures
open ProfileAUVWClauses (Query)

open FamilyFaceGeometry (cell coordAt cell_mem)
open ProfileAFormalFaces ProfileACompactFlow
open Averaged4eMeasure (occupied occupied_iff)
open Averaged4eInterpretation (ScenarioFor)
open ProfileAUVWInterpretation (Witness)
open ProfileARowCertificates (maskFace)
open Set MeasureTheory
open InvariantPhysicalMeans (faceMean weight)
noncomputable section
set_option maxRecDepth 10000

theorem inventory : ordinary.length = 3 ∧ residuals.length = 51 ∧
    (atlas.map Row.members).Nodup := by decide

theorem impossible {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (q : State)
    (hq : ∀ i, 0 < q i) (test : Query) (w : Witness)
    (scenario : ScenarioFor [] test (params B q) w)
    (kind : test ≠ .subfaces)
    (outside : test = .root → ∀ R ∈ atlas, ¬fits (params B q) w R) : False := by
  obtain ⟨hp,rep⟩ := normalized_representation hB q hq
  have signs (i j : Fin 6) : ProfileACanonical.RealizesSign (variant o i j)
      (BulkDistinct.matrix (params B q) i j) := by
    rw [rep]
    have same := PositiveEquilibriumNormalization.interaction_signs B q (diagonal_negative hB) hq i j
    exact ⟨fun h => same.2.2.mpr ((hB i j).1 h),fun h => same.2.1.mpr ((hB i j).2.1 h),
      fun h => same.1.mpr ((hB i j).2.2 h)⟩
  have laws := valid test o _ hp signs w scenario outside
  cases test with
  | facet => exact DistinctFinite.facet _ laws
  | subfaces => exact (kind rfl).elim
  | root => exact DistinctFinite.root _ laws

variable {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
include hB hq heq

private theorem transport : FamilyFacePlacement.Transport B r (params B q) :=
  ⟨DistinctGeometry.original_physical hB r q hq heq,DistinctGeometry.missing_signs hB r q hq heq,
   DistinctGeometry.negative_missing hB r q hq heq,DistinctGeometry.transport_edge hB r q hq heq⟩

theorem facet_sinks : ProfileAProperGraphCommon.FacetSinks B r := by
  apply FamilyFacePlacement.sinks (cells := []) (transport hB r q hq heq)
  exact fun w h => impossible hB q hq .facet w h (by simp) (by simp)

omit hB hq heq in
def Matches (a : Finset Mask) (R : Row) : Prop :=
  (∀ s, s ∈ a ↔ s ∈ R.members) ∧ ∀ g ∈ R.gains, 0 < formalRate B r (cell g.1) g.2

theorem placement (active : Nat → Prop) (graph : ProfileAUVWCoverage.TwoSided B r active)
    (a : Finset Mask) (nonempty : a.Nonempty) (membership : ∀ s ∈ a, active s.val)
    (comp : ∀ s ∈ a, ∀ i, 0 < formalRate B r (cell s) i → ∃ t ∈ a, formalRate B r (cell t) i < 0) :
    ∃ R ∈ atlas, Matches (B := B) r a R := by
  let w := FamilyFacePlacement.witness active a
  have data := FamilyFacePlacement.root_scenario (transport hB r q hq heq) active graph a nonempty membership comp
  by_contra none
  apply impossible hB q hq .root w data (by simp)
  intro _ R member fit
  apply none
  refine ⟨R,member,fit.1,?_⟩
  intro g hg
  have missing : ∀ row ∈ atlas, ∀ pair ∈ row.gains, resident pair.1 pair.2 = false := by decide
  exact (DistinctGeometry.missing_signs hB r q hq heq _ _ (missing R member g hg)).1.mpr (fit.2 g hg)

omit hB hq heq in
private theorem selected_of_ordinary (U : State) (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (R : Row) (member : R ∈ ordinary) (fit : Matches (B := B) r (occupied U μ) R)
    (mean : ∀ s ∈ occupied U μ, faceMean μ (populations U) (cell s) = formalFace B r (cell s)) :
    ∃ b, DistinctBoundary.SelectedCells B r U μ b := by
  obtain ⟨b,shape,gains⟩ : ∃ b : DistinctBoundary.Terminal,
      R.members.map Fin.val = b.faces ∧
      R.gains = [(26,5),(28,0),(Fin.ofNat 64 b.source,2)] := by
    simp only [ordinary,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨.f,rfl,rfl⟩
    · exact ⟨.e,rfl,rfl⟩
    · exact ⟨.both,rfl,rfl⟩
  have pos (s : Mask) (h : s ∈ R.members) := (occupied_iff U μ s).mp ((fit.1 s).mpr h)
  have gain (s : Mask) (i : Fin 6) (hs : s ∈ R.members) (hg : (s,i) ∈ R.gains) :
      0 < perCapita B r (faceMean μ (populations U) (maskFace s.val)) i := by
    change 0 < perCapita B r (faceMean μ (populations U) (cell s)) i
    rw [mean s ((fit.1 s).mpr hs)]
    exact fit.2 _ hg
  have subs : ∀ row ∈ ordinary, ∀ g ∈ row.gains, g.1 ∈ row.members := by decide
  have named (s : Mask) (i : Fin 6) (hg : (s,i) ∈ R.gains) :=
    gain s i (subs R member (s,i) hg) hg
  refine ⟨b,⟨?_,?_,named 26 5 (by simp [gains]),named 28 0 (by simp [gains]),?_⟩⟩
  · intro S outside
    obtain ⟨s,rfl⟩ := cell.surjective S
    refine le_antisymm (le_of_not_gt (fun h => outside ?_)) (InvariantPhysicalMeans.weight_nonnegative ..)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s.val,shape ▸ List.mem_map_of_mem ((fit.1 s).mp
      ((occupied_iff U μ s).mpr h)),rfl⟩)
  · intro n hn
    rw [← shape] at hn
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hn
    exact pos s hs
  · have hg := named (Fin.ofNat 64 b.source) 2 (by simp [gains])
    cases b <;> exact hg

/-- Any remaining saturated boundary chain measure must occupy one of the explicit
residual selections. Proper-facet acyclicity supplies the resident attractors. -/
theorem residual_of_saturation
    (U : State) (hU : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
    (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _))
    (step : model.flow 1 '' (K : Set _) = (K : Set _))
    (boundary : ∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _))
    (saturated : ∀ i, (∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0) :
    ∃ members ∈ residuals, Matches (B := B) r (occupied U μ) ⟨members,gainsFor members⟩ := by
  have principal := DistinctPrincipal.original_principal hB
  have sinks := facet_sinks hB r q hq heq
  have invI := fun t (ht : t ∈ Icc (0:ℝ) 1) => inv t ht.1
  have d := Averaged4eMeasure.selection_data_of_principal principal r U model μ invI saturated
  obtain ⟨active,graph,mem⟩ := Averaged4eMeasure.recurrent_graph_of_available principal r q U hq heq sinks hU model
    (ResidentFacetInduction.available_of_facet_sinks B r U principal sinks hU model) K chain step boundary μ (inv 1 zero_le_one) carried d
  obtain ⟨R,member,fit⟩ := placement hB r q hq heq active graph _ d.nonempty mem d.compensate
  rcases List.mem_append.mp member with ordinary | rest
  · obtain ⟨_,_,phys,_⟩ := invariant_physical_decomposition B r U model μ invI
    obtain ⟨b,cells⟩ := selected_of_ordinary (B := B) r U μ R ordinary fit (by
      intro s hs
      obtain ⟨res,abs⟩ := phys (cell s) ((occupied_iff U μ s).mp hs)
      exact formalFace_unique_of_principal B r principal _ _ abs (fun i hi => (res i hi).2))
    obtain ⟨i,pos⟩ := DistinctBoundary.selected_integral_positive hB r q U hq heq model μ invI b cells
    exact False.elim ((saturated i).not_gt pos)
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp rest
    exact ⟨l,hl,fit⟩

end

end Maths.SixSpeciesClassification.DistinctReduction
