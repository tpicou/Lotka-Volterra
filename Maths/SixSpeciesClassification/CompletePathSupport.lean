import Maths.SixSpeciesClassification.ClosedFaceFlow

/-! Exact support of actual complete box paths is constant. Every return
limit therefore belongs to the closed initial coordinate face. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.CompletePathSupport
open ProfileARealization PositiveEquilibriumNormalization
noncomputable section

theorem flow_zero_iff (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (i : Fin 6) (t : ℝ) (ht : 0 ≤ t) (z : CompactBoxFlow.Box U) :
    (model.flow t z).val i = 0 ↔ z.val i = 0 := by
  let v := ProfileACompactFlow.populations U
  let g := ProfileAPermanenceCriterion.rates B r U
  have path : Continuous fun s => v i (model.flow s z) :=
    (v i).continuous.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
  have rate : Continuous fun s => g i (model.flow s z) :=
    (g i).continuous.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
  have he := TerminalTrap.coordinate_evolution
    (fun s => v i (model.flow s z)) (fun s => g i (model.flow s z)) path rate ht
    (fun s hs => ProfileACompactFlow.populations_ode B r U model i z s hs.1)
  rw [model.zero] at he
  change v i (model.flow t z) = 0 ↔ v i z = 0
  rw [he,mul_eq_zero]
  simp only [Real.exp_ne_zero,or_false]

theorem path_zero_iff (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (i : Fin 6) (a b : ℝ) : (path a).val i = 0 ↔ (path b).val i = 0 := by
  have ordered (s t : ℝ) (hst : s ≤ t) : (path t).val i = 0 ↔ (path s).val i = 0 := by
    have h := flow_zero_iff B r U model i (t-s) (sub_nonneg.mpr hst) (path s)
    rw [complete s (t-s) (sub_nonneg.mpr hst),add_sub_cancel] at h
    exact h
  rcases le_total a b with h | h
  · exact (ordered a b h).symm
  · exact ordered b a h

theorem path_positive_iff (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (i : Fin 6) (a b : ℝ) : 0 < (path a).val i ↔ 0 < (path b).val i := by
  have hzero := path_zero_iff B r U model path complete i a b
  have ha := (path a).property.1 i
  have hb := (path b).property.1 i
  constructor
  · intro hp
    exact lt_of_le_of_ne hb (fun h => hp.ne' (hzero.mpr h.symm))
  · intro hp
    exact lt_of_le_of_ne ha (fun h => hp.ne' (hzero.mp h.symm))

theorem zero_at_limit {α : Type*} (l : Filter α) [l.NeBot]
    (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (times : α → ℝ) (y : CompactBoxFlow.Box U)
    (limit : Tendsto (path ∘ times) l (𝓝 y)) (i : Fin 6)
    (absent : (path 0).val i = 0) : y.val i = 0 := by
  have closed : IsClosed {z : CompactBoxFlow.Box U | z.val i = 0} :=
    isClosed_eq (ProfileACompactFlow.populations U i).continuous continuous_const
  apply closed.mem_of_tendsto limit
  exact Filter.Eventually.of_forall (fun a =>
    (path_zero_iff B r U model path complete i (times a) 0).mpr absent)

theorem positive_limit_implies_initial {α : Type*} (l : Filter α) [l.NeBot]
    (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (times : α → ℝ) (y : CompactBoxFlow.Box U)
    (limit : Tendsto (path ∘ times) l (𝓝 y)) (i : Fin 6)
    (positive : 0 < y.val i) : 0 < (path 0).val i := by
  apply lt_of_le_of_ne ((path 0).property.1 i)
  intro h
  exact positive.ne' (zero_at_limit l B r U model path complete times y limit i h.symm)

end
end Maths.SixSpeciesClassification.CompletePathSupport
