import Maths.SixSpeciesClassification.ProfileAUVWInterpretation
import Maths.SixSpeciesClassification.ProfileAUVWTransport

/-! A counterexample to any of the three original-coefficient conditions
produces a witness for the corresponding finite test. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWPlacement
open Maths.Counterexample ProfileAFormalFaces ProfileAUVWBoundary ProfileAUVWMixtures
open ProfileAUVWRealization ProfileAUVWCoverage ProfileAUVWGeometry ProfileAUVWTransport
open ProfileAUVWInterpretation ProfileAUVWClauses ProfileAUVWAtlas
open ProfileARowCertificates (maskFace)
noncomputable section

abbrev Impossible (k : Relative) (B : Interaction) (q : State) (test : Query) :=
  ∀ w, ¬ Scenario k test (params k B q) w

variable {k : Relative} {B : Interaction} (hB : Realizes k B) (r q : State)
  (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
include hB hq heq

private theorem graph_edge {a : Nat → Prop} (w : Witness)
    (labels : ∀ s, w.active s ↔ a (original k s).val)
    (bounded : ∀ n, a n → n < 64) (s : Mask) (hs : w.active s) (dir : Bool)
    (edge : ∃ n, a n ∧ (if dir then ProfileAProperGraphCommon.WeakEdge B r (original k s).val n
      else ProfileAProperGraphCommon.WeakEdge B r n (original k s).val)) :
    ∃ t, if dir then Edge (params k B q) w s t else Edge (params k B q) w t s := by
  obtain ⟨n,hn,e⟩ := edge
  let t := (original k).symm ⟨n,bounded n hn⟩
  have index : (original k t).val = n := by simp [t]
  have ht := (labels t).mpr (index ▸ hn)
  rw [← index] at e
  refine ⟨t,?_⟩
  cases dir with
  | true => exact ⟨hs,ht,transport_edge hB r q hq heq s t e⟩
  | false => exact ⟨ht,hs,transport_edge hB r q hq heq t s e⟩

theorem sinks (impossible : Impossible k B q .facet) : ProfileAProperGraphCommon.FacetSinks B r := by
  classical
  intro i a bound omitted nonempty ph
  by_contra! failure
  let w : Witness := ⟨fun s => a (original k s).val,fun _ => False,
    fun j => permutation k j = i,0⟩
  apply impossible w
  refine {
    existsActive := ?existsActive, activeBound := ?activeBound, activePhysical := fun s hs =>
      original_physical hB r q hq heq s (ph _ hs)
    outgoing := ?outgoing, incoming := ?incoming, existsChosen := ?existsChosen, chosenBound := ?chosenBound,
    chosenValid := ?chosenValid, compensate := ?compensate, hasOmitted := ?hasOmitted, omitted := ?omitted,
    outerValid := ?outerValid, outerRows := ?outerRows, strictSub := ?strictSub, outsideRoots := ?outsideRoots }
  case existsActive =>
    intro _
    obtain ⟨n,hn⟩ := nonempty
    refine ⟨(original k).symm ⟨n,bound n hn⟩,?_⟩
    simpa [w] using hn
  case activeBound =>
    intro s hs
    apply (proper_iff k s).mp
    have b := bound _ hs
    have no := omitted _ hs
    have full : ∀ j, ProfileACanonical.present 63 j := by decide
    by_contra! ge
    exact no (show ProfileACanonical.present (original k s).val i by
      rw [show (original k s).val = 63 by omega]; exact full i)
  case outgoing =>
    intro _ s hs
    apply graph_edge hB r q hq heq w (fun _ => Iff.rfl) bound s hs true
    exact failure _ hs
  case hasOmitted => exact fun _ => (permutation k).surjective i
  case omitted =>
    rintro _ s j hs (rfl : permutation k j = i)
    apply Bool.eq_false_iff.mpr
    intro res
    have mem := (original_mem k s j).mpr res
    exact omitted _ hs ((Finset.mem_filter.mp mem).2)
  all_goals simp [w]

theorem escapes (impossible : Impossible k B q .subfaces) (n : Nat)
    (positive : 0 < n) (proper : n < 63) (physicalOuter : ProfileACompensationRules.Physical B r n) :
    RelativeFacePersistence.RelativeEscapes B r (maskFace n) := by
  classical
  intro weights nonneg zero total
  by_contra! sat
  let outer := (original k).symm ⟨n,by omega⟩
  have index : (original k outer).val = n := by simp [outer]
  have face : cell k outer = maskFace n := by rw [← mask_original,index]
  let w : Witness := ⟨fun _ => False,fun s => 0 < weights (cell k s),
    fun i => resident outer i = true,outer⟩
  have valid (s : Mask) (hs : w.chosen s) :
      RelativeFacePersistence.RelativePhysical B r (cell k outer) (cell k s) := by
    rw [face]
    by_contra no
    exact (ne_of_gt hs) (zero _ no)
  have strict (s : Mask) (hs : w.chosen s) : s ≠ outer ∧ isSub s outer = true := by
    have sub := (valid s hs).1
    exact ⟨fun eq => (Finset.ssubset_iff_subset_ne.mp sub).2 (congrArg (cell k) eq),
      (isSub_iff ..).mpr ((subset_iff ..).mp (Finset.ssubset_iff_subset_ne.mp sub).1)⟩
  apply impossible w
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
    obtain ⟨s,rfl⟩ := (cell k).surjective T
    exact le_of_not_gt (none s)
  case chosenBound =>
    intro s hs
    have prop : outer.val < 63 := (proper_iff k outer).mp (index ▸ proper)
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
    exact physical_cell hB r q hq heq s (valid s hs).2
  case compensate =>
    intro _ s i hs absent needed gain
    have residentOuter : resident outer i = true := needed rfl
    have mem : permutation k i ∈ maskFace n := face ▸ (cell_mem ..).mpr residentOuter
    have pos := (missing_signs hB r q hq heq s i absent).1.mpr gain
    obtain ⟨T,weight,loss⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
      weights _ nonneg (sat ⟨_,mem⟩) _ hs pos
    obtain ⟨t,rfl⟩ := (cell k).surjective T
    exact ⟨t,weight,negative_missing hB r q hq heq t i loss⟩
  case outerValid =>
    refine fun _ => ⟨?_,(proper_iff k outer).mp (index ▸ proper),
      original_physical hB r q hq heq outer (index ▸ physicalOuter)⟩
    intro eq
    change outer = 0 at eq
    rw [eq,original_zero] at index
    omega
  case outerRows => exact fun _ _ h => h
  all_goals simp [w]

omit hB hq heq in
private theorem atlas_gains_missing (k : Relative) : ∀ R ∈ atlas k, ∀ i, ∀ s ∈ R.gains i,
    resident s i = false := by cases k <;> decide

theorem placement (impossible : Impossible k B q .root) : GraphPlacement k B r := by
  classical
  intro active graph a nonempty labels comp
  obtain ⟨bounded,ph,next,prev⟩ := graph
  let w : Witness := ⟨fun s => active (original k s).val,fun s => s ∈ a,fun _ => False,0⟩
  have membership (s : Mask) (hs : s ∈ a) : w.active s := by
    obtain ⟨t,eq,hit⟩ := labels s hs
    rw [← mask_original] at eq
    change active (original k s).val
    rwa [← ProfileAStateSupport.maskFace_injective eq]
  have bound64 : ∀ n, active n → n < 64 := fun n hn => Nat.lt_trans (bounded n hn) (by decide)
  by_contra none
  apply impossible w
  refine {
    existsActive := fun _ => nonempty.imp (fun s hs => membership s hs)
    activeBound := fun s hs => (proper_iff k s).mp (bounded _ hs)
    activePhysical := fun s hs => original_physical hB r q hq heq s (ph _ hs)
    outgoing := ?outgoing, incoming := ?incoming, existsChosen := fun _ => nonempty
    chosenBound := fun s hs => (proper_iff k s).mp (bounded _ (membership _ hs))
    chosenValid := membership, compensate := ?compensate, hasOmitted := ?hasOmitted, omitted := ?omitted, outerValid := ?outerValid,
    outerRows := ?outerRows, strictSub := ?strictSub, outsideRoots := ?outsideRoots }
  case outgoing =>
    intro _ s hs
    exact graph_edge hB r q hq heq w (fun _ => Iff.rfl) bound64 s hs true (next _ hs)
  case incoming =>
    intro _ s hs
    exact graph_edge hB r q hq heq w (fun _ => Iff.rfl) bound64 s hs false (prev _ hs)
  case compensate =>
    intro _ s i hs absent _ gain
    obtain ⟨t,ht,loss⟩ := comp s hs (permutation k i) ((missing_signs hB r q hq heq s i absent).1.mpr gain)
    exact ⟨t,ht,negative_missing hB r q hq heq t i loss⟩
  case outsideRoots =>
    intro _ R hR fits
    apply none
    refine ⟨R,hR,fun s hs => fits.1 s hs,?_,?_⟩
    · intro i s hs hg
      exact (missing_signs hB r q hq heq s i (atlas_gains_missing k R hR i s hg)).1.mpr
        (fits.2.1 i s hs hg)
    · intro weak active35
      apply le_of_not_gt
      exact fun gain => (fits.2.2 weak active35).not_gt ((missing_signs hB r q hq heq 35 2 (by decide)).1.mp gain)
  all_goals simp

end
end Maths.SixSpeciesClassification.ProfileAUVWPlacement
