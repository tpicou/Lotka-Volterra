import Maths.SixSpeciesClassification.JointRecords

/-! A single law annihilating both endpoints of an actual connecting orbit.
The chosen compact boundary set and the true record list stay fixed.
The laws may depend on the connection. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.JointAnchor
open Maths.Counterexample ProfileACompactFlow ProfileAAmbientResidentCores
  CondensedResidentCores ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open ProfileARowCertificates (maskFace)
open FamilyFaceGeometry (cell)
open RelayChain.Obstructions (Admissible)
open InvariantPhysicalMeans (weight faceMean)
open CompactBoxFlow (Box)
open Set MeasureTheory Relation
noncomputable section

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r U : State} {e : Entry}
  {model : CompactBoxFlow.Model (vectorField B r) U}
  {K : Set (Box U)} {D : Data B r U model} {ds : List Record}

/-- All these statements concern the very same boundary set K. -/
structure Witness (σ : Equiv.Perm (Fin 6)) (ds : List Record)
    (D : Data B r U model) (K : Set (Box U)) : Prop where
  inhabited : K.Nonempty
  boundary : ∀ x ∈ K, ∃ i, x.val i = 0
  rates : EndpointRates D
  cover : Coverage ds σ B r (connection D K)
  reach : ∀ a b, (cores D K a).Nonempty → (cores D K b).Nonempty →
    ReflTransGen (connection D K) a b
  laws : ∀ x : K, ∃ t : LocalMixture σ B r (combine ds), Hits D K t.toWeightedFaces ∧
    ∀ i, 0 < x.val.val (σ i) → mixtureRate σ B r t.w i = 0

/-- Each resident of either endpoint is positive at time zero of this path.
Use one law for the point, before choosing the species. -/
theorem Witness.joint (w : Witness σ ds D K) {a b : Mask} (edge : connection D K a b) :
    ∃ t : LocalMixture σ B r (combine ds), Hits D K t.toWeightedFaces ∧
      ∀ i, (σ i ∈ maskFace a.val ∨ σ i ∈ maskFace b.val) →
        mixtureRate σ B r t.w i = 0 := by
  obtain ⟨_,x,p,_,hp,_,complete,past,future⟩ := edge
  obtain ⟨t,hit,zero⟩ := w.laws x
  refine ⟨t,hit,?_⟩
  intro i hi
  apply zero i
  rw [← hp]
  rcases hi with ha | hb
  · exact ResidentCoreConnection.positive_of_resident_limit B r U model p complete past (σ i)
      (fun _ hz => ((D a).exact_support hz).1 (σ i) ha) 0
  · exact ResidentCoreConnection.positive_of_resident_limit B r U model p complete future (σ i)
      (fun _ hz => ((D b).exact_support hz).1 (σ i) hb) 0

/-- A necessary condition on a step of an actual return, written in catalogue
labels. Membership in a graph overapproximation alone provides no law. -/
def Permits (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State)
    (ds : List Record) (s t : Mask) : Prop :=
  s ≠ t ∧
  (∃ d ∈ ds, d.contains s ∧ d.contains t) ∧
  (∃ i, σ i ∉ cell ((encode σ).symm s) ∧ σ i ∉ cell ((encode σ).symm t)) ∧
  (∀ i, resident t i = true → resident s i = false → positive σ B r s i) ∧
  (∀ i, resident s i = true → resident t i = false → ¬ positive σ B r t i) ∧
  ∃ v : LocalMixture σ B r (combine ds), ∀ i,
    (resident s i = true ∨ resident t i = true) → mixtureRate σ B r v.w i = 0

theorem Witness.step (w : Witness σ ds D K) {a b : Mask}
    (edge : connection D K a b) (back : ReflTransGen (connection D K) b a) :
    Permits σ B r ds (encode σ a) (encode σ b) := by
  obtain ⟨d,hd,da,db,_⟩ := w.cover a b edge back
  obtain ⟨⟨k,ka,kb⟩,gain,loss⟩ := w.rates.connection_signs w.boundary edge
  obtain ⟨v,_,zero⟩ := w.joint edge
  have mem (s : Mask) (i : Fin 6) :
      σ i ∈ maskFace s.val ↔ resident (encode σ s) i = true := by
    have h := mem_display σ (encode σ s) i
    rw [Equiv.symm_apply_apply] at h
    exact h
  refine ⟨fun h => edge.1 ((encode σ).injective h),⟨d,hd,da,db⟩,?_,?_,?_,v,?_⟩
  · obtain ⟨i,rfl⟩ := σ.surjective k
    refine ⟨i,?_⟩
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact ⟨ka,kb⟩
  · intro i hb ha
    unfold positive
    rw [Equiv.symm_apply_apply]
    exact gain (σ i) ((mem b i).mpr hb)
      (fun h => Bool.false_ne_true (ha.symm.trans ((mem a i).mp h)))
  · intro i ha hb
    unfold positive
    rw [Equiv.symm_apply_apply]
    exact (loss (σ i) ((mem a i).mpr ha)
      (fun h => Bool.false_ne_true (hb.symm.trans ((mem b i).mp h)))).not_gt
  · intro i hi
    exact zero i (hi.imp (mem a i).mpr (mem b i).mpr)

theorem Witness.path (w : Witness σ ds D K) {a b : Mask}
    (out : ReflTransGen (connection D K) a b) (back : ReflTransGen (connection D K) b a) :
    ReflTransGen (Permits σ B r ds) (encode σ a) (encode σ b) := by
  induction out with
  | refl => exact .refl
  | tail init edge ih =>
    exact (ih (ReflTransGen.head edge back)).tail (w.step edge (back.trans init))

/-- Retain the pointwise laws in the proof of local mixture extraction.
All occupied faces intersect actual cores, even though the invariant
probability in the boundary theorem lives on the continuous hull. -/
theorem failure_witness (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
    (equilibrium : HasPositiveEquilibrium B r) (flow : ReturnFlow e σ B r)
    (truth : ∀ d, d ∈ ds ↔ d ∈ e.records ∧ d.agrees (positive σ B r))
    (bad : ¬ Permanent B r) :
    ∃ (U : State) (model : CompactBoxFlow.Model (vectorField B r) U)
      (D : Data B r U model) (K : Set (Box U)), Witness σ ds D K := by
  obtain ⟨U,hU,model,_,K,chain,step,boundary,measures⟩ :=
    failure_boundary_mixture hn ha r bad
  have principal := principal_of_admissible hn ha
  obtain ⟨D,_,ratesD,decomp⟩ := flow.every_box U hU model
  obtain ⟨loc,cov,_⟩ := decomp K K.isCompact step boundary
  obtain ⟨a,_,paths⟩ := loc.component K.nonempty chain
  have reach (s t : Mask) (hs : (cores D K s).Nonempty) (ht : (cores D K t).Nonempty) :
      ReflTransGen (connection D K) s t := ((paths s hs).2).trans (paths t ht).1
  have cover : Coverage ds σ B r (connection D K) := by
    intro s t edge back
    obtain ⟨d,hd,x,y,agree⟩ := cov s t edge back
    exact ⟨d,(truth d).mpr ⟨hd,agree⟩,x,y,agree⟩
  refine ⟨U,model,D,K,K.nonempty,boundary,ratesD,cover,reach,?_⟩
  intro u
  have hx : u.val ∈ CompactFlowHull.hull model.flow 1 (K : Set _) :=
    ⟨0,⟨le_rfl,zero_le_one⟩,u.val,u.property,model.zero u.val⟩
  obtain ⟨μ,inv,carry,nn,total,full,physical,rates⟩ := measures u.val hx
  let label : Mask ≃ Face := (encode σ).symm.trans cell
  let w (s : Mask) := weight μ (populations U) (label s)
  have unique (S : Face) (hm : 0 < weight μ (populations U) S) :
      faceMean μ (populations U) S = formalFace B r S := by
    obtain ⟨res,abs⟩ := physical S hm
    exact formalFace_unique_of_principal B r principal S _ abs (fun i hi => (res i hi).2)
  have phys (s : Mask) (hs : 0 < w s) :
      ProfileACompensationRules.Physical B r ((encode σ).symm s).val := by
    intro i hi
    change 0 < formalFace B r (label s) i
    rw [← unique _ hs]
    exact ((physical _ hs).1 i hi).1
  have recon (i : Fin 6) : mixtureRate σ B r w i =
      ∑ S, weight μ (populations U) S * perCapita B r (faceMean μ (populations U) S) (σ i) := by
    change (∑ s, weight μ (populations U) (label s) * formalRate B r (label s) (σ i)) = _
    rw [Equiv.sum_comp label (fun S => weight μ (populations U) S * formalRate B r S (σ i))]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : 0 < weight μ (populations U) S
    · rw [unique _ h]; rfl
    · rw [le_antisymm (le_of_not_gt h) (nn S),zero_mul,zero_mul]
  let v : WeightedFaces σ B r := {
    w := w
    nonneg := fun s => nn (label s)
    mass := (Equiv.sum_comp label (weight μ (populations U))).trans total
    proper := by
      intro s hs eq
      change label s = Finset.univ at eq
      exact hs.ne' ((congrArg (weight μ (populations U)) eq).trans full)
    physical := phys
    resident_zero := fun s _ i hi =>
      formalFace_resident_of_principal B r principal _ _ ((mem_display σ s i).mpr hi)
    saturated := fun i => (recon i).trans_le (rates (σ i)).1 }
  have hit : Hits D K v := fun s hs =>
    core_hit_of_weight D K step boundary μ (inv 1 zero_le_one) carry _ hs (phys s hs)
  have inside (s : Mask) (hs : 0 < v.w s) : (combine ds).contains s := by
    have other : ∃ t, 0 < v.w t ∧ (encode σ).symm t ≠ (encode σ).symm s := by
      by_contra! only
      exact v.not_singleton principal equilibrium _ only
    obtain ⟨t,ht,ne⟩ := other
    have out := reach _ _ (hit s hs) (hit t ht)
    have back := reach _ _ (hit t ht) (hit s hs)
    obtain ⟨b,first,rest⟩ := out.cases_head.resolve_left ne.symm
    obtain ⟨d,hd,src,_,_⟩ := cover _ _ first (rest.trans back)
    exact (combine_scope ds s).mpr ⟨d,hd,by simpa only [Equiv.apply_symm_apply] using src⟩
  exact ⟨⟨v,inside⟩,hit,fun i hi => (recon i).trans ((rates (σ i)).2 hi)⟩

/-- The finite target. Every pair of positive-mass faces must communicate
using only the joint-law steps above. No inference from a merely formal edge
to the existence of a law is used. -/
theorem failure_joint_paths (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
    (equilibrium : HasPositiveEquilibrium B r) (ok : e.valid = true)
    (flow : ReturnFlow e σ B r) (bad : ¬ Permanent B r) :
    ∃ ds : List Record, ds ≠ [] ∧ ds.Sublist e.records ∧
      (∀ d, d ∈ ds ↔ d ∈ e.records ∧ d.agrees (positive σ B r)) ∧
      (∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) ∧
      (combine ds).agrees (positive σ B r) ∧ ∃ v : LocalMixture σ B r (combine ds),
      ∀ s t, 0 < v.w s → 0 < v.w t → ReflTransGen (Permits σ B r ds) s t := by
  classical
  let ds := e.records.filter fun d => decide (d.agrees (positive σ B r))
  have truth (d) : d ∈ ds ↔ d ∈ e.records ∧ d.agrees (positive σ B r) := by simp [ds]
  obtain ⟨U,model,D,K,w⟩ := failure_witness hn ha equilibrium flow truth bad
  obtain ⟨x,hx⟩ := w.inhabited
  obtain ⟨v,hit,_⟩ := w.laws ⟨x,hx⟩
  refine ⟨ds,?_,List.filter_sublist,truth,?_,combine_agrees _ _ (fun d hd => ((truth d).mp hd).2),
    v,?_⟩
  · obtain ⟨s,hs⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
      (by rw [v.mass]; exact zero_lt_one)
    obtain ⟨t,ht,_⟩ := (combine_scope ds s).mp (v.inside s hs)
    exact fun h => by simp [h] at ht
  · intro d hd t ht
    obtain ⟨i,p⟩ := (truth d).mp hd
    obtain ⟨j,q⟩ := (truth t).mp ht
    exact compatible_of_agree ok i j p q
  · intro s t hs ht
    have out := w.reach _ _ (hit s hs) (hit t ht)
    have back := w.reach _ _ (hit t ht) (hit s hs)
    simpa only [Equiv.apply_symm_apply] using w.path out back

open Lean Elab Command in
run_cmd do
  for decl in #[``Witness.joint, ``Witness.step, ``Witness.path,
      ``failure_witness, ``failure_joint_paths] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.CondensedReturns.JointAnchor
