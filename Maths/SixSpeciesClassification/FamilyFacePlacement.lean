import Maths.SixSpeciesClassification.Averaged4eInterpretation
import Maths.SixSpeciesClassification.ProfileAUVWCoverage

namespace Maths.SixSpeciesClassification.FamilyFacePlacement
open Maths.Counterexample ProfileAFormalFaces ProfileAUVWMixtures ProfileAUVWClauses
open FamilyFaceGeometry Averaged4eInterpretation Averaged4eClauses
open ProfileAUVWInterpretation (Witness isSub_iff)
open ProfileARowCertificates (maskFace)
noncomputable section

/-- Support and sign information transported from the original equations. -/
structure Transport {P : Type} [Family P] (B : Interaction) (r : State) (p : P) : Prop where
  physical : ∀ s : Mask, ProfileACompensationRules.Physical B r s.val → FamilyFaceGeometry.physical p s
  missing : ∀ s i, resident s i = false →
    (0 < formalRate B r (cell s) i ↔ 0 < coordAt p s i) ∧
    (formalRate B r (cell s) i < 0 ↔ coordAt p s i < 0)
  loss : ∀ s i, formalRate B r (cell s) i < 0 → resident s i = false ∧ coordAt p s i < 0
  edge : ∀ s t : Mask, ProfileAProperGraphCommon.WeakEdge B r s.val t.val →
    s ≠ t ∧
    (∀ i, resident t i = true → resident s i = false → 0 ≤ coordAt p s i) ∧
    (∀ i, resident s i = true → resident t i = false → coordAt p t i ≤ 0)

variable {P : Type} [Family P] {B : Interaction} {r : State} {p : P}
variable (T : Transport B r p)
include T

theorem graph_edge {a : Nat → Prop} (w : Witness)
    (labels : ∀ s, w.active s ↔ a s.val)
    (bounded : ∀ n, a n → n < 64) (s : Mask) (hs : w.active s) (dir : Bool)
    (edge : ∃ n, a n ∧ (if dir then ProfileAProperGraphCommon.WeakEdge B r s.val n
      else ProfileAProperGraphCommon.WeakEdge B r n s.val)) :
    ∃ t, if dir then Edge p w s t else Edge p w t s := by
  obtain ⟨n,hn,e⟩ := edge
  let t : Mask := ⟨n,bounded n hn⟩
  have ht := (labels t).mpr hn
  refine ⟨t,?_⟩
  cases dir with
  | true => exact ⟨hs,ht,T.edge s t e⟩
  | false => exact ⟨ht,hs,T.edge t s e⟩
theorem sinks {cells : List CellRow} (impossible : ∀ w, ¬ScenarioFor cells .facet p w) : ProfileAProperGraphCommon.FacetSinks B r := by
  classical
  intro i a bound omitted nonempty ph
  by_contra! failure
  let w : Witness := ⟨fun s => a s.val,fun _ => False,
    fun j => j = i,0⟩
  apply impossible w
  refine {
    existsActive := ?existsActive, activeBound := ?activeBound, activePhysical := fun s hs =>
      T.physical s (ph _ hs)
    outgoing := ?outgoing, incoming := ?incoming, existsChosen := ?existsChosen, chosenBound := ?chosenBound,
    chosenValid := ?chosenValid, compensate := ?compensate, hasOmitted := ?hasOmitted, omitted := ?omitted,
    outerValid := ?outerValid, outerRows := ?outerRows, strictSub := ?strictSub, outsideRoots := ?outsideRoots }
  case existsActive =>
    intro _
    obtain ⟨n,hn⟩ := nonempty
    refine ⟨⟨n,bound n hn⟩,?_⟩
    simpa [w] using hn
  case activeBound =>
    intro s hs
    have b := bound _ hs
    have no := omitted _ hs
    have full : ∀ j, ProfileACanonical.present 63 j := by decide
    by_contra! ge
    exact no (show ProfileACanonical.present s.val i by
      rw [show s.val = 63 by omega]; exact full i)
  case outgoing =>
    intro _ s hs
    apply graph_edge T w (fun _ => Iff.rfl) bound s hs true
    exact failure _ hs
  case hasOmitted => exact fun _ => ⟨i,rfl⟩
  case omitted =>
    rintro _ s j hs (rfl : j = i)
    apply Bool.eq_false_iff.mpr
    intro res
    have mem := (ProfileAUVWGeometry.present_iff s j).mpr res
    exact omitted _ hs ((Finset.mem_filter.mp mem).2)
  all_goals simp [w]

theorem escapes {cells : List CellRow} (n : Nat) (impossible : ∀ w : Witness, w.outer.val = n → ¬ScenarioFor cells .subfaces p w)
    (positive : 0 < n) (proper : n < 63) (physicalOuter : ProfileACompensationRules.Physical B r n) :
    RelativeFacePersistence.RelativeEscapes B r (maskFace n) := by
  classical
  intro weights nonneg zero total
  by_contra! sat
  let outer := (⟨n,by omega⟩ : Mask)
  have index : outer.val = n := rfl
  have face : cell outer = maskFace n := rfl
  let w : Witness := ⟨fun _ => False,fun s => 0 < weights (cell s),
    fun i => resident outer i = true,outer⟩
  have valid (s : Mask) (hs : w.chosen s) :
      RelativeFacePersistence.RelativePhysical B r (cell outer) (cell s) := by
    rw [face]
    by_contra no
    exact (ne_of_gt hs) (zero _ no)
  have strict (s : Mask) (hs : w.chosen s) : s ≠ outer ∧ isSub s outer = true := by
    have sub := (valid s hs).1
    exact ⟨fun eq => (Finset.ssubset_iff_subset_ne.mp sub).2 (congrArg (cell) eq),
      (isSub_iff ..).mpr ((Finset.ssubset_iff_subset_ne.mp sub).1)⟩
  apply impossible w rfl
  refine {
    existsActive := ?existsActive, activeBound := ?activeBound, activePhysical := ?activePhysical, outgoing := ?outgoing, incoming := ?incoming,
    existsChosen := ?existsChosen, chosenBound := ?chosenBound, chosenValid := ?chosenValid, compensate := ?compensate, hasOmitted := ?hasOmitted,
    omitted := ?omitted, outerValid := ?outerValid, outerRows := ?outerRows, strictSub := fun _ => strict, outsideRoots := ?outsideRoots }
  case existsChosen =>
    intro _
    by_contra! none
    apply total.not_ge
    apply Finset.sum_nonpos
    intro T _
    obtain ⟨s,rfl⟩ := (cell).surjective T
    exact le_of_not_gt (none s)
  case chosenBound =>
    intro s hs
    have prop : outer.val < 63 := (show outer.val < 63 from proper)
    by_contra! ge
    have eq : s = 63 := Fin.ext (by change s.val = 63; omega)
    have sub := (isSub_iff ..).mp (strict s hs).2
    rw [eq,show maskFace (63 : Mask).val = Finset.univ by decide] at sub
    have full : maskFace outer.val = maskFace (63 : Mask).val := by
      rw [show maskFace (63 : Mask).val = Finset.univ by decide]
      exact Finset.Subset.antisymm (Finset.subset_univ _) sub
    have equal := congrArg Fin.val (ProfileAStateSupport.maskFace_injective full)
    change outer.val = 63 at equal
    omega
  case chosenValid =>
    intro s hs
    exact T.physical s (valid s hs).2
  case compensate =>
    intro _ s i hs absent needed gain
    have residentOuter : resident outer i = true := needed rfl
    have mem : i ∈ maskFace n := face ▸ (cell_mem ..).mpr residentOuter
    have pos := (T.missing s i absent).1.mpr gain
    obtain ⟨T,weight,loss⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
      weights _ nonneg (sat ⟨_,mem⟩) _ hs pos
    obtain ⟨t,rfl⟩ := (cell).surjective T
    exact ⟨t,weight,T.loss t i loss⟩
  case outerValid =>
    refine fun _ => ⟨?_,(show outer.val < 63 from proper),
      T.physical outer (show ProfileACompensationRules.Physical B r outer.val from physicalOuter)⟩
    intro eq
    change outer = 0 at eq
    rw [eq] at index
    omega
  case outerRows => exact fun _ _ h => h
  all_goals simp [w]

omit T in
def witness (active : Nat → Prop) (a : Finset Mask) : Witness :=
  ⟨fun s => active s.val,fun s => s ∈ a,fun _ => False,0⟩

theorem root_scenario (active : Nat → Prop)
    (graph : ProfileAUVWCoverage.TwoSided B r active) (a : Finset Mask) (nonempty : a.Nonempty)
    (membership : ∀ s ∈ a, active s.val)
    (comp : ∀ s ∈ a, ∀ i, 0 < formalRate B r (cell s) i →
      ∃ t ∈ a, formalRate B r (cell t) i < 0) : ScenarioFor [] .root p (witness active a) := by
  classical
  obtain ⟨bounded,ph,next,prev⟩ := graph
  let w : Witness := ⟨fun s => active s.val,fun s => s ∈ a,fun _ => False,0⟩
  have bound64 : ∀ n, active n → n < 64 := fun n hn => Nat.lt_trans (bounded n hn) (by decide)
  change ScenarioFor [] .root p w
  refine {
    existsActive := fun _ => nonempty.imp (fun s hs => membership s hs)
    activeBound := fun s hs => bounded _ hs
    activePhysical := fun s hs => T.physical s (ph _ hs)
    outgoing := ?outgoing, incoming := ?incoming, existsChosen := fun _ => nonempty
    chosenBound := fun s hs => bounded _ (membership _ hs)
    chosenValid := membership, compensate := ?compensate, hasOmitted := ?hasOmitted, omitted := ?omitted, outerValid := ?outerValid,
    outerRows := ?outerRows, strictSub := ?strictSub, outsideRoots := ?outsideRoots }
  case outgoing =>
    intro _ s hs
    exact graph_edge T w (fun _ => Iff.rfl) bound64 s hs true (next _ hs)
  case incoming =>
    intro _ s hs
    exact graph_edge T w (fun _ => Iff.rfl) bound64 s hs false (prev _ hs)
  case compensate =>
    intro _ s i hs absent _ gain
    obtain ⟨t,ht,loss⟩ := comp s hs i ((T.missing s i absent).1.mpr gain)
    exact ⟨t,ht,T.loss t i loss⟩
  case outsideRoots => simp
  all_goals simp

end

end Maths.SixSpeciesClassification.FamilyFacePlacement
