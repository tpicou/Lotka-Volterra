import Maths.SixSpeciesClassification.ProfileAResidentAttractor
import Maths.SixSpeciesClassification.CompactFlowHull

/-! Continuous-time resident attractors of the original Profile A box
flow, constructed from the checked sampled trapping cores. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.ProfileAResidentFlowAttractor
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization ResidentMeanBridge
noncomputable section

structure Data (U : State) (S : Face)
    (F : ℝ → ClosedFaceFlow.Space U S → ClosedFaceFlow.Space U S) where
  sampled : ProfileAResidentAttractor.Data U S F
  residentSet : Set (ClosedFaceFlow.Space U S)
  hull_eq : residentSet = CompactFlowHull.hull F sampled.step sampled.residentSet
  compact_residentSet : IsCompact residentSet
  nonempty_residentSet : residentSet.Nonempty
  invariant : ∀ t ≥ 0, F t '' residentSet = residentSet
  floor : ℝ
  floor_pos : 0 < floor
  lower : ∀ z ∈ residentSet, ∀ i ∈ S, floor ≤ z.val.val i
  attracts : ∀ z, (∀ i ∈ S, 0 < z.val.val i) →
    ∀ O, IsOpen O → residentSet ⊆ O → ∀ᶠ t : ℝ in atTop, F t z ∈ O

theorem exists_data_of_sample (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (outer : Nat) (houterlo : 0 < outer) (houterhi : outer < 63)
    (sample : ProfileAResidentAttractor.Data U (maskFace outer) (ClosedFaceFlow.flow B r U model (maskFace outer))) :
    Nonempty (Data U (maskFace outer) (ClosedFaceFlow.flow B r U model (maskFace outer))) := by
  classical
  let S := maskFace outer
  have finite_nonempty : ∀ s : Fin 63, 0 < s.val → (maskFace s.val).Nonempty := by decide
  let : Nonempty S := (finite_nonempty ⟨outer,houterhi⟩ houterlo).to_subtype
  let Y := ClosedFaceFlow.Space U S
  let F := ClosedFaceFlow.flow B r U model S
  have hF := ClosedFaceFlow.continuous_flow B r U model S
  have h0 := ClosedFaceFlow.flow_zero B r U model S
  have hadd := ClosedFaceFlow.flow_add B r U model S
  let v := ClosedFaceFlow.populations U S
  let g := rateFunction B r v
  have positive_preserved (i : Fin 6) (z : Y) (hz : 0 < v i z)
      (t : ℝ) (ht : 0 ≤ t) : 0 < v i (F t z) := by
    have path : Continuous fun s => v i (F s z) :=
      (v i).continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
    have rate : Continuous fun s => g i (F s z) :=
      (g i).continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
    have he := TerminalTrap.coordinate_evolution
      (fun s => v i (F s z)) (fun s => g i (F s z)) path rate ht
      (fun s hs => ClosedFaceFlow.populations_ode B r U model S i z s hs.1)
    have hzero : F 0 z = z := h0 z
    rw [hzero] at he
    rw [he]
    exact mul_pos hz (Real.exp_pos _)
  let N := CompactFlowHull.hull F sample.step sample.residentSet
  have hNc : IsCompact N := CompactFlowHull.compact F hF sample.step sample.compact_residentSet
  have hNn : N.Nonempty := CompactFlowHull.nonempty F h0 sample.step_pos.le sample.nonempty_residentSet
  have positive (i : S) (z : Y) (hz : z ∈ N) : 0 < v i z := by
    obtain ⟨s,hs,x,hx,rfl⟩ := hz
    apply positive_preserved i x _ s hs.1
    exact sample.floor_pos.trans_le
      (sample.core_lower x (interior_subset (sample.inside_core hx)) i i.property)
  choose d hd hbound using fun i : S => hNc.exists_forall_le' (v i).continuous.continuousOn
    (a := (0:ℝ)) (fun z hz => positive i z hz)
  let δ := Finset.univ.inf' Finset.univ_nonempty d
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => hd i)
  have attracts (z : Y) (hz : ∀ i ∈ S, 0 < z.val.val i)
      (O : Set Y) (hO : IsOpen O) (hNO : N ⊆ O) :
      ∀ᶠ t : ℝ in atTop, F t z ∈ O := by
    apply CompactFlowHull.attracts F hF hadd sample.step_pos sample.compact_residentSet z ?_ hO hNO
    intro W hW hMW
    obtain ⟨start,hstart⟩ := sample.enters_core z hz
    obtain ⟨R,hR⟩ := eventually_atTop.mp (sample.attracts_core W hW hMW)
    refine eventually_atTop.mpr ⟨start+R,fun n hn => ?_⟩
    have hsub : R ≤ n-start := by omega
    have hmem : (F sample.step)^[n-start] ((F sample.step)^[start] z) ∈ W :=
      hR (n-start) hsub ⟨(F sample.step)^[start] z,hstart start le_rfl,rfl⟩
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : start ≤ n),
      CompactFlowHull.iterate_step F h0 hadd sample.step_pos.le] at hmem
    exact hmem
  exact ⟨{
    sampled := sample
    residentSet := N
    hull_eq := rfl
    compact_residentSet := hNc
    nonempty_residentSet := hNn
    invariant := CompactFlowHull.invariant F h0 hadd sample.step_pos sample.invariant_step
    floor := δ
    floor_pos := hδ
    lower := fun z hz i hi =>
      (Finset.inf'_le d (Finset.mem_univ (⟨i,hi⟩ : S))).trans (hbound ⟨i,hi⟩ z hz)
    attracts := attracts
  }⟩

theorem exists_data_of_face_conditions (B : Interaction) (r U : State)
    (conditions : ProfileAResidentPersistence.FaceConditions B r) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (outer : Nat) (houterlo : 0 < outer) (houterhi : outer < 63)
    (houter : Physical B r outer) :
    Nonempty (Data U (maskFace outer) (ClosedFaceFlow.flow B r U model (maskFace outer))) :=
  exists_data_of_sample B r U model outer houterlo houterhi (Classical.choice
    (ProfileAResidentAttractor.exists_data_of_face_conditions B r U conditions hU model outer houterlo houterhi houter))

theorem exists_data (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (outer : Nat) (houterlo : 0 < outer) (houterhi : outer < 63)
    (houter : Physical B r outer) :
    Nonempty (Data U (maskFace outer) (ClosedFaceFlow.flow B r U model (maskFace outer))) :=
  exists_data_of_face_conditions B r U
    (ProfileAResidentPersistence.canonical_conditions B r q hB hq heq) hU model outer houterlo houterhi
    houter

end
end Maths.SixSpeciesClassification.ProfileAResidentFlowAttractor
