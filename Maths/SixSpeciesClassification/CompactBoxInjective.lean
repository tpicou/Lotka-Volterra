import Maths.SixSpeciesClassification.CompactBoxFlow

/-! Finite-time injectivity of the actual compact ODE flow and an invariant-set
intersection rule. No ambient negative-time flow is required. -/
namespace Maths.SixSpeciesClassification.CompactBoxInjective
open Set Function
open CompactBoxFlow
noncomputable section

/-- Smooth-vector-field uniqueness applied backward along a finite positive
time interval. Derivatives at time zero are not required by the model. -/
theorem time_injective (f : State → State) (hf : ContDiff ℝ 1 f) (U : State)
    (model : Model f U) (T : ℝ) (hT : 0 ≤ T) : Injective (model.flow T) := by
  intro x y hxy
  obtain ⟨K,hK⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Icc (0 : State) U) isCompact_Icc
  have continuous_path (z : Box U) : Continuous (fun t => (model.flow t z).val) :=
    continuous_subtype_val.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
  have he := ODE_solution_unique_of_mem_Icc_left
    (v := fun _ => f) (s := fun _ => Icc (0 : State) U) (a := 0) (b := T)
    (fun _ _ => hK) (continuous_path x).continuousOn
    (fun t ht => (model.deriv x t ht.1).hasDerivWithinAt)
    (fun t _ => (model.flow t x).property) (continuous_path y).continuousOn
    (fun t ht => (model.deriv y t ht.1).hasDerivWithinAt)
    (fun t _ => (model.flow t y).property) (congrArg Subtype.val hxy)
  apply Subtype.ext
  simpa only [model.zero] using he ⟨le_rfl,hT⟩

/-- A fully invariant set is also backward closed under an injective map,
even when the ambient map is not surjective. -/
theorem invariant_preimage {X : Type*} (F : X → X) (hF : Injective F)
    (N : Set X) (invariant : F '' N = N) {x : X} (hx : F x ∈ N) : x ∈ N := by
  have himage : F x ∈ F '' N := by rwa [invariant]
  obtain ⟨y,hy,he⟩ := himage
  exact hF he ▸ hy

/-- A fully invariant set meeting a nonnegative-time hull of K already
meets K. Only injectivity and set invariance at the relevant times are used. -/
theorem intersects_interval_hull {X : Type*} (F : ℝ → X → X)
    (injective : ∀ t ≥ 0, Injective (F t)) (N K : Set X) (T : ℝ)
    (invariant : ∀ t ≥ 0, F t '' N = N)
    (hmeet : (N ∩ image2 F (Icc 0 T) K).Nonempty) : (N ∩ K).Nonempty := by
  obtain ⟨y,hyN,t,ht,x,hx,rfl⟩ := hmeet
  exact ⟨x,invariant_preimage (F t) (injective t ht.1) N (invariant t ht.1) hyN,hx⟩

/-- The intersection rule for the actual compact smooth-field ODE model. -/
theorem model_intersects_interval_hull (f : State → State) (hf : ContDiff ℝ 1 f)
    (U : State) (model : Model f U) (N K : Set (Box U)) (T : ℝ)
    (invariant : ∀ t ≥ 0, model.flow t '' N = N)
    (hmeet : (N ∩ image2 model.flow (Icc 0 T) K).Nonempty) : (N ∩ K).Nonempty :=
  intersects_interval_hull model.flow (time_injective f hf U model) N K T invariant hmeet

end
end Maths.SixSpeciesClassification.CompactBoxInjective
