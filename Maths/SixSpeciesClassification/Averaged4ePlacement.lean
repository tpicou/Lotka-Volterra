import Maths.SixSpeciesClassification.Averaged4eInterpretation
import Maths.SixSpeciesClassification.FamilyFacePlacement

namespace Maths.SixSpeciesClassification.Averaged4ePlacement
open Maths.Counterexample ProfileAFormalFaces ProfileAUVWMixtures ProfileAUVWClauses
open Averaged4eGeometry Averaged4eInterpretation Averaged4eClauses Averaged4eRealization
open ProfileAUVWInterpretation (Witness isSub_iff)
open ProfileARowCertificates (maskFace)
noncomputable section

abbrev ImpossibleFor (cells : List CellRow) (B : Interaction) (q : State) (test : Query) :=
  ∀ w, ¬ScenarioFor cells test (params B q) w

abbrev Impossible := ImpossibleFor atlas

variable {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q : State)
  (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
include hB hq heq

theorem transport : FamilyFacePlacement.Transport B r (params B q) :=
  ⟨original_physical hB r q hq heq,missing_signs hB r q hq heq,
   negative_missing hB r q hq heq,transport_edge hB r q hq heq⟩

theorem sinks {cells : List CellRow} (impossible : ImpossibleFor cells B q .facet) :
    ProfileAProperGraphCommon.FacetSinks B r :=
  FamilyFacePlacement.sinks (transport hB r q hq heq) impossible

theorem escapes {cells : List CellRow} (impossible : ImpossibleFor cells B q .subfaces) (n : Nat)
    (positive : 0 < n) (proper : n < 63) (physicalOuter : ProfileACompensationRules.Physical B r n) :
    RelativeFacePersistence.RelativeEscapes B r (maskFace n) :=
  FamilyFacePlacement.escapes (transport hB r q hq heq) n (fun w _ => impossible w)
    positive proper physicalOuter

/-- The finite root records in original population coordinates. -/
def Matches (B : Interaction) (r : State) (a : Finset Mask) (R : CellRow) : Prop :=
  (∀ s, s ∈ a ↔ s ∈ R.members) ∧ ∀ g ∈ R.guards, formalRate B r (cell g.1) g.2 ≤ 0

omit hB hq heq in
set_option maxRecDepth 10000 in
private theorem guards_missing : ∀ R ∈ atlas, ∀ g ∈ R.guards, resident g.1 g.2 = false := by decide

theorem placement_for (cells : List CellRow) (subset : ∀ R ∈ cells, R ∈ atlas)
    (impossible : ImpossibleFor cells B q .root) (active : Nat → Prop)
    (graph : ProfileAUVWCoverage.TwoSided B r active) (a : Finset Mask) (nonempty : a.Nonempty)
    (membership : ∀ s ∈ a, active s.val)
    (comp : ∀ s ∈ a, ∀ i, 0 < formalRate B r (cell s) i →
      ∃ t ∈ a, formalRate B r (cell t) i < 0) : ∃ R ∈ cells, Matches B r a R := by
  classical
  obtain ⟨bounded,ph,next,prev⟩ := graph
  let w : Witness := ⟨fun s => active s.val,fun s => s ∈ a,fun _ => False,0⟩
  have bound64 : ∀ n, active n → n < 64 := fun n hn => Nat.lt_trans (bounded n hn) (by decide)
  by_contra none
  apply impossible w
  refine {
    existsActive := fun _ => nonempty.imp (fun s hs => membership s hs)
    activeBound := fun s hs => bounded _ hs
    activePhysical := fun s hs => original_physical hB r q hq heq s (ph _ hs)
    outgoing := ?outgoing, incoming := ?incoming, existsChosen := fun _ => nonempty
    chosenBound := fun s hs => bounded _ (membership _ hs)
    chosenValid := membership, compensate := ?compensate, hasOmitted := ?hasOmitted, omitted := ?omitted, outerValid := ?outerValid,
    outerRows := ?outerRows, strictSub := ?strictSub, outsideRoots := ?outsideRoots }
  case outgoing =>
    intro _ s hs
    exact FamilyFacePlacement.graph_edge (transport hB r q hq heq) w (fun _ => Iff.rfl) bound64 s hs true (next _ hs)
  case incoming =>
    intro _ s hs
    exact FamilyFacePlacement.graph_edge (transport hB r q hq heq) w (fun _ => Iff.rfl) bound64 s hs false (prev _ hs)
  case compensate =>
    intro _ s i hs absent _ gain
    obtain ⟨t,ht,loss⟩ := comp s hs i ((missing_signs hB r q hq heq s i absent).1.mpr gain)
    exact ⟨t,ht,negative_missing hB r q hq heq t i loss⟩
  case outsideRoots =>
    intro _ R hR fit
    apply none
    refine ⟨R,hR,fit.1,?_⟩
    intro g hg
    exact le_of_not_gt fun h => (fit.2 g hg).not_gt
      ((missing_signs hB r q hq heq _ _ (guards_missing R (subset R hR) g hg)).1.mp h)
  all_goals simp

theorem placement (impossible : Impossible B q .root) (active : Nat → Prop)
    (graph : ProfileAUVWCoverage.TwoSided B r active) (a : Finset Mask) (nonempty : a.Nonempty)
    (membership : ∀ s ∈ a, active s.val)
    (comp : ∀ s ∈ a, ∀ i, 0 < formalRate B r (cell s) i →
      ∃ t ∈ a, formalRate B r (cell t) i < 0) : ∃ R ∈ atlas, Matches B r a R :=
  placement_for hB r q hq heq atlas (fun _ h => h) impossible active graph a nonempty membership comp

end

end Maths.SixSpeciesClassification.Averaged4ePlacement
