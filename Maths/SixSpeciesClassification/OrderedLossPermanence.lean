import Maths.SixSpeciesClassification.FiniteMixturePermanence
import Maths.SixSpeciesClassification.NormalizedFaceTransport
import Maths.SixSpeciesClassification.OrderedLossSelections
import Maths.SixSpeciesClassification.OrderedLossFacetCertificate
import Maths.SixSpeciesClassification.OrderedLossPlacementCertificate
import Maths.SixSpeciesClassification.Relabeling

namespace Maths.SixSpeciesClassification.OrderedLossPermanence
open Maths.Counterexample OrderedLossFamily OrderedLossAtlas FamilyOrderCertificate
open FamilyFaceGeometry ProfileAUVWMixtures ProfileAFormalFaces OrderedMixtureLaw
open ProfileAUVWClauses (Query)
open ProfileAUVWInterpretation (Witness)
open Averaged4eInterpretation (ScenarioFor)
open NormalizedFaceTransport (normalized)
noncomputable section

variable {o : Fin 4} {B : Interaction} (h : Realizes o B) (r q : State)
  (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)

include h hq in
private theorem good : Good (normalized B q) :=
  principal (normalized_signs h q hq)

include h hq in
private theorem impossible (test : Query) (kind : test ≠ .subfaces) (w : Witness)
    (scenario : ScenarioFor [] test (normalized B q) w)
    (outside : test = .root → ∀ R ∈ rows, ¬R.fits (normalized B q) w) : False := by
  let bits := Fin.ofNat 64 o.val
  have sign : ∀ i j, ProfileACanonical.RealizesSign (config.pattern bits i j)
      (matrix (normalized B q) i j) := by
    change ∀ i j, ProfileACanonical.RealizesSign (pattern (Fin.ofNat 4 bits.val) i j) _
    rw [(by decide : ∀ o : Fin 4, Fin.ofNat 4 (Fin.ofNat 64 o.val).val = o) o]
    exact normalized_signs h q hq
  have laws := FamilyOrderCertificate.valid config test bits _ (good h q hq) sign w scenario outside
  cases test with
  | facet => exact OrderedLossFinite.facet _ laws
  | root => exact OrderedLossFinite.placement _ laws
  | subfaces => contradiction

include h hq heq
theorem facet_sinks : ProfileAProperGraphCommon.FacetSinks B r := by
  apply FamilyFacePlacement.sinks (cells := []) (NormalizedFaceTransport.transport
    (diagonal h) hq heq (principal h) (good h q hq))
  exact fun w sc => impossible h q hq .facet (by decide) w sc (by simp)

set_option maxRecDepth 8192 in
theorem mixtures_invade : FiniteMixturePermanence.MixturesInvade B r := by
  classical
  intro active graph a member w hw total
  by_contra! sat
  let p := normalized B q
  have hp : Good p := good h q hq
  have T := NormalizedFaceTransport.transport (diagonal h) hq heq (principal h) hp
  obtain ⟨withMass,_⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos w (total ▸ zero_lt_one)
  have comp (s : Mask) (hs : s ∈ a) (i : Fin 6) (gain : 0 < formalRate B r (cell s) i) :
      ∃ t ∈ a, formalRate B r (cell t) i < 0 := by
    obtain ⟨t,_,loss⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate w _
      (fun t => (hw t).le) (sat i) ⟨s,hs⟩ (hw _) gain
    exact ⟨t.val,t.property,loss⟩
  let witness := FamilyFacePlacement.witness active a
  have sc := FamilyFacePlacement.root_scenario T active graph a ⟨withMass.val,withMass.property⟩ member comp
  obtain ⟨R,hr,fit⟩ : ∃ R ∈ rows, R.fits p witness := by
    by_contra! none
    exact impossible h q hq .root (by decide) witness sc (fun _ => none)
  have equal : a = R.members.toFinset := Finset.ext (fun s => (fit.1 s).trans List.mem_toFinset.symm)
  subst a
  let x := fun s : Mask => formalFace (matrix p) (intrinsic p) (cell s)
  have pos (s : Mask) (hs : s ∈ R.members) (i : Fin 6) (hi : s.val.testBit i.val = true) :
      0 < x s i := by
    have phys := T.physical s (graph.2.1 _ (member s (List.mem_toFinset.mpr hs)))
    simpa [x,cell_apply,population_eq p hp s i,show resident s i = true from hi] using phys i hi
  let L : Law R.members := {
    mass := w, positive := hw, total := total, point := x, present := pos
    absent := fun s i hi => formalFace_absent _ _ _ i (fun inside => by
      have yes := (cell_mem s i).mp inside
      change s.val.testBit i.val = true at yes
      simp [hi] at yes) }
  have face (s : Mask) : L.atNode s.val = x s := funext (L.face_at s)
  have scale (s : Mask) (i : Fin 6) : formalRate B r (cell s) i =
      PositiveEquilibriumNormalization.speed B q i * perCapita (matrix p) (intrinsic p) (x s) i := by
    rw [NormalizedFaceTransport.rate_scale (diagonal h) hq heq (principal h) hp s i]
    exact congrArg _ (rate_eq p hp s i).symm
  have H : OrderedLossSelections.Conditions R (matrix p) (intrinsic p) L := by
    constructor
    · intro s _ i hi
      rw [face]
      exact formalFace_resident_of_principal _ _ hp _ i ((cell_mem ..).mpr hi)
    · intro g hg
      have absent : ∀ R ∈ rows, ∀ g ∈ R.rates, resident g.1 g.2.1 = false := by decide
      have ident : perCapita (matrix p) (intrinsic p) (L.atNode g.1.val) g.2.1 = coordAt p g.1 g.2.1 := by
        rw [face]
        exact (rate_eq p hp _ _).trans (by simp [rate,absent R hr g hg])
      have test := fit.2 g hg
      cases b : g.2.2 <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,not_lt]
    · intro i
      have bound := sat i
      simp_rw [scale,←mul_assoc,mul_comm (w _) (PositiveEquilibriumNormalization.speed B q i),mul_assoc] at bound
      rw [←Finset.mul_sum] at bound
      have mean : ∑ s, w s * perCapita (matrix p) (intrinsic p) (x s.val) i ≤ 0 := by
        by_contra! positive
        exact (not_lt_of_ge bound) (mul_pos
          (PositiveEquilibriumNormalization.speed_positive B q (diagonal h) hq i) positive)
      change perCapita (matrix p) (intrinsic p) L.bar i ≤ 0
      calc
        _ = ∑ s, w s * perCapita (matrix p) (intrinsic p) (x s.val) i :=
          (Covariance.mean_affine w (fun j s => x s.val j) (matrix p i) (intrinsic p i) total).symm
        _ ≤ 0 := mean
  have diag := PositiveEquilibriumNormalization.diagonal_minus_one B q (diagonal h) hq
  exact OrderedLossSelections.excludes (normalized_signs h q hq) diag _ R hr L H

theorem end_to_end :
    Permanent B r ∧ ∀ z : State, (∀ i, 0 < z i) →
      ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → State, y 0 = z → Solution B r y → ∀ t ≥ 0, y t = x t :=
  FiniteMixturePermanence.end_to_end r q hq heq rank (ranked h) (diagonal h) (principal h)
    (facet_sinks h r q hq heq) (mixtures_invade h r q hq heq)

omit h hq heq

theorem qualitatively_permanent {o : Fin 4} {A : Interaction} (hA : Realizes o A) : QualitativelyPermanent A := by
  intro B signs r equilibrium
  obtain ⟨q,hq,heq⟩ := equilibrium
  suffices hB : Realizes o B from (end_to_end hB r q hq heq).1
  intro i j
  refine ⟨?_,fun h => (signs i j).2.mpr ((hA i j).2.1 h),
    fun h => (signs i j).1.mpr ((hA i j).2.2 h)⟩
  intro h
  have zero := (hA i j).1 h
  have transfer := signs i j
  rw [zero] at transfer
  exact le_antisymm (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.2.mp hb)))
    (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.1.mp hb)))

theorem canonical_qualitatively_permanent (o : Fin 4) (A : Interaction)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (canonicalPattern o i j) (A i j)) :
    QualitativelyPermanent A := by
  apply (qualitative_relabel_iff (permutation o) A).mp
  apply qualitatively_permanent (o := o)
  intro i j
  rw [binding]
  exact signs _ _

/-- The census-labelled matrix has a unique positive global forward solution from every
positive initial state, and common permanence bounds for that realization. -/
theorem canonical_end_to_end (o : Fin 4) (B : Interaction)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (canonicalPattern o i j) (B i j))
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) :
    Permanent B r ∧ ∀ z : State, (∀ i, 0 < z i) →
      ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → State, y 0 = z → Solution B r y → ∀ t ≥ 0, y t = x t := by
  refine ⟨canonical_qualitatively_permanent o B signs B (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩) r
    ⟨q,hq,heq⟩,fun z hz => ?_⟩
  let σ := permutation o
  have disp : Realizes o (relabel σ B) := fun i j => binding o i j ▸ signs (σ i) (σ j)
  have hd (i : Fin 6) : B i i < 0 := (signs i i).2.2 (by simp [canonicalPattern])
  have ranked : DissipativeBounds.PositiveRanked B (rank ∘ σ.symm) := by
    intro i j neq gain
    have pos : 0 < relabel σ B (σ.symm i) (σ.symm j) := by simpa [relabel] using gain
    exact OrderedLossFamily.ranked disp _ _ (fun e => neq (σ.symm.injective e)) pos
  obtain ⟨x,hx0,hx,_⟩ := ProfileAFlowExistence.exists_ranked_solution B r z _ ranked hd (fun i => (hz i).le)
  exact ⟨x,hx0,hx,DissipativeBounds.solution_positive B r x hx (hx0 ▸ hz),fun y hy0 hy =>
    ProfileAFlowExistence.solution_unique B r hy hx (hy0.trans hx0.symm)⟩

end

end Maths.SixSpeciesClassification.OrderedLossPermanence
