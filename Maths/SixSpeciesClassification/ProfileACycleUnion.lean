import Maths.SixSpeciesClassification.ProfileACycleUnionBinding
import Maths.SixSpeciesClassification.ProfileACompactFlow
import Maths.SixSpeciesClassification.FiniteGrowthSeparation
import Mathlib.Logic.Relation

/-! Arbitrary unions of actual directed cycle vertices satisfy the proved
local support and escape conditions. The invariant consumer requires explicit
mass support on those vertices; it does not assert dynamical localization. -/
namespace Maths.SixSpeciesClassification.ProfileACycleUnion
open Set MeasureTheory
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization ProfileACycleGraphCommon
  ProfileASupportCoverage ProfileARootCoverage ProfileARootApplication
open ProfileAProperGraphCommon (WeakEdge ActualEdge)
open ProfileAActualMeans (masks)
noncomputable section

theorem relation_cycle_successor {α : Type*} (R : α → α → Prop) {s : α}
    (h : Relation.TransGen R s s) : ∃ t, Relation.TransGen R t t ∧ R s t := by
  obtain ⟨t,hst,hts⟩ := Relation.TransGen.head'_iff.mp h
  exact ⟨t,Relation.TransGen.tail' hts hst,hst⟩

theorem relation_cycle_predecessor {α : Type*} (R : α → α → Prop) {s : α}
    (h : Relation.TransGen R s s) : ∃ t, Relation.TransGen R t t ∧ R t s := by
  obtain ⟨t,hst,hts⟩ := Relation.TransGen.tail'_iff.mp h
  exact ⟨t,Relation.TransGen.head' hts hst,hts⟩

theorem relation_cycle_of_mutual_reachable {α : Type*} (R : α → α → Prop)
    {s t : α} (hne : s ≠ t) (forward : Relation.ReflTransGen R s t)
    (backward : Relation.ReflTransGen R t s) : Relation.TransGen R s s := by
  rcases forward.cases_head with he | ⟨u,hsu,hut⟩
  · exact False.elim (hne he)
  · exact Relation.TransGen.head' hsu (hut.trans backward)

theorem two_sided_good (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (active : Nat → Prop)
    (hbounded : ∀ s, active s → s < 63)
    (hphysical : ∀ s, active s → Physical B r s)
    (hnext : ∀ s, active s → ∃ t, active t ∧ WeakEdge B r s t)
    (hprev : ∀ s, active s → ∃ t, active t ∧ WeakEdge B r t s) :
    ∀ s, active s → Good B r s := by
  classical
  intro s hs
  by_contra hg
  apply ProfileACycleUnionBinding.no_bad_two_sided B r q hB hq heq active
    (ActualEdge B r active) hbounded ⟨s,hs⟩ hphysical
  · exact fun _ _ h => h.1
  · exact fun _ _ h => h.2.1
  · exact fun _ _ h => h.2.2
  · intro u hu
    obtain ⟨v,hv,hedge⟩ := hnext u hu
    exact ⟨v,hu,hv,hedge⟩
  · intro u hu
    obtain ⟨v,hv,hedge⟩ := hprev u hu
    exact ⟨v,hv,hu,hedge⟩
  · exact ⟨s,hs,hg⟩

def BoundaryEdge (B : Interaction) (r : State) (s t : Nat) : Prop :=
  s < 63 ∧ t < 63 ∧ Physical B r s ∧ Physical B r t ∧ WeakEdge B r s t

def Cyclic (B : Interaction) (r : State) (s : Nat) : Prop :=
  Relation.TransGen (BoundaryEdge B r) s s

theorem cyclic_good (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) :
    ∀ s, Cyclic B r s → Good B r s := by
  apply two_sided_good B r q hB hq heq (Cyclic B r)
  · intro s hs
    obtain ⟨t,ht,hedge⟩ := relation_cycle_successor (BoundaryEdge B r) hs
    exact hedge.1
  · intro s hs
    obtain ⟨t,ht,hedge⟩ := relation_cycle_successor (BoundaryEdge B r) hs
    exact hedge.2.2.1
  · intro s hs
    obtain ⟨t,ht,hedge⟩ := relation_cycle_successor (BoundaryEdge B r) hs
    exact ⟨t,ht,hedge.2.2.2.2⟩
  · intro s hs
    obtain ⟨t,ht,hedge⟩ := relation_cycle_predecessor (BoundaryEdge B r) hs
    exact ⟨t,ht,hedge.2.2.2.2⟩

/-- Any vertex mutually reachable with a distinct vertex has the actual
selected support and strict escape. No simple-cycle extraction is needed. -/
theorem scc_good (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) {s t : Nat} (hne : s ≠ t)
    (forward : Relation.ReflTransGen (BoundaryEdge B r) s t)
    (backward : Relation.ReflTransGen (BoundaryEdge B r) t s) : Good B r s :=
  cyclic_good B r q hB hq heq s
    (relation_cycle_of_mutual_reachable (BoundaryEdge B r) hne forward backward)

/-- Positive masses may occupy any union of actual graph cycles. The
original weights are retained, including zeros, and no single SCC is chosen. -/
theorem physical_cycle_union_exclusion (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (w : Cell → ℝ) (x : Cell → State)
    (hw : ∀ S, 0 ≤ w S) (htotal : 0 < ∑ S, w S)
    (hcoverage : ∀ S, 0 < w S → ∃ s, Cyclic B r s ∧ support s = S)
    (hphysical : ∀ mask, 0 < w (support mask) → FacePhysical B r mask (x (support mask)))
    (hrows : ∀ i, ∑ S, w S * growth B r (x S) i ≤ 0) : False := by
  have covered (S : Cell) (hS : 0 < w S) :
      ∃ k : Fin 8, support (masks k) = S ∧ 0 < Rate B r (masks k) (escapeSpecies k) := by
    obtain ⟨s,hs,he⟩ := hcoverage S hS
    obtain ⟨k,hk,hg⟩ := cyclic_good B r q hB hq heq s hs
    exact ⟨k,by rw [hk]; exact he,by rw [hk]; exact hg⟩
  apply physical_escape_exclusion B r q hB hq heq w x hw htotal
  · intro S hnot
    by_contra hn
    have hpos : 0 < w S := lt_of_le_of_ne (hw S) (Ne.symm hn)
    obtain ⟨k,hk,hg⟩ := covered S hpos
    apply hnot
    rw [← hk]
    exact (by decide : ∀ k : Fin 8, support (masks k) ∈ selectedCells) k
  · exact hphysical
  · intro k hk
    obtain ⟨l,hl,hg⟩ := covered (support (masks k)) hk
    have hlk : l = k := support_masks_injective hl
    subst l
    have hx := hphysical (masks k) hk
    have he : x (support (masks k)) = formalFace B r (maskFace (masks k)) := by
      apply formalFace_unique B r hB
      · intro i hi
        exact hx.absent i (by simpa [maskFace] using hi)
      · intro i hi
        exact hx.resident i (by simpa [maskFace] using hi)
    simpa only [Rate,formalRate,← he] using hg
  · exact hrows

/-- The actual constructed flow's invariant mean cannot be saturated when
all positive-mass support cells are graph-cyclic. This coverage premise is
explicit; no recurrent-set or chain-component theorem is asserted here. -/
theorem invariant_cycle_union_positive (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (hcoverage : ∀ S, 0 < InvariantPhysicalMeans.weight μ (ProfileACompactFlow.populations U) S →
      ∃ s, Cyclic B r s ∧ support s = S) :
    ∃ i, 0 < ∫ z, growth B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U)) := by
  by_contra! hrows
  apply physical_cycle_union_exclusion B r q hB hq heq
    (InvariantPhysicalMeans.weight μ (ProfileACompactFlow.populations U))
    (InvariantPhysicalMeans.faceMean μ (ProfileACompactFlow.populations U))
    (InvariantPhysicalMeans.weight_nonnegative μ (ProfileACompactFlow.populations U))
  · rw [InvariantPhysicalMeans.weights_sum_one]
    norm_num
  · exact hcoverage
  · intro mask hm
    apply ProfileASupportCoverage.conditional_mean_physical μ (ProfileACompactFlow.populations U)
      model.flow model.continuous model.zero hinv B r (ProfileACompactFlow.populations_nonnegative U)
    · intro i x t ht
      exact ProfileACompactFlow.populations_ode B r U model i x t ht.1
    · exact hm
  · intro i
    have hg := InvariantPhysicalMeans.growth_reconstruction μ (ProfileACompactFlow.populations U) B r i
    change (∫ z, growth B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) =
      ∑ S, InvariantPhysicalMeans.weight μ (ProfileACompactFlow.populations U) S *
        growth B r (InvariantPhysicalMeans.faceMean μ (ProfileACompactFlow.populations U) S) i at hg
    rw [← hg]
    exact hrows i

/-- One strictly positive species weight vector works on every graph-cyclic
physical face, even when the vertices belong to different components. -/
theorem common_positive_weights (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) :
    ∃ p : Fin 6 → ℝ, (∀ i, 0 < p i) ∧
      ∀ s, Cyclic B r s → 0 < ∑ i, p i * Rate B r s i := by
  classical
  let P : Cell → Prop := fun S => ∃ s, Cyclic B r s ∧ support s = S
  have escape : ∀ w : Cell → ℝ, (∀ S, 0 ≤ w S) →
      (∀ S, ¬ P S → w S = 0) → 0 < ∑ S, w S →
      ∃ i, 0 < ∑ S, w S * formalRate B r S i := by
    intro w hw hzero htotal
    by_contra! hrows
    have hc (S : Cell) (hS : 0 < w S) : P S := by
      by_contra hn
      rw [hzero S hn] at hS
      exact (lt_irrefl 0 hS)
    apply physical_cycle_union_exclusion B r q hB hq heq w
      (formalFace B r) hw htotal hc
    · intro mask hm
      obtain ⟨s,hs,he⟩ := hc (support mask) hm
      obtain ⟨t,ht,hedge⟩ := relation_cycle_successor (BoundaryEdge B r) hs
      have hphys : Physical B r s := hedge.2.2.1
      have hface : maskFace s = support mask := he
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        exact formalFace_absent B r (support mask) i (by simpa [support] using hi)
      · intro i hi
        have hm' : i ∈ support mask := by simpa [support] using hi
        change ∀ i ∈ maskFace s, 0 < formalFace B r (maskFace s) i at hphys
        rw [hface] at hphys
        exact hphys i hm'
      · intro i hi
        exact formalFace_resident B r hB (support mask) i (by simpa [support] using hi)
    · exact hrows
  obtain ⟨p,hp,hg⟩ := FiniteGrowthSeparation.positive_weights_of_selected_mixtures
    (fun S : Cell => formalRate B r S) P escape
  exact ⟨p,hp,fun s hs => hg (support s) ⟨s,hs,rfl⟩⟩

end
end Maths.SixSpeciesClassification.ProfileACycleUnion
