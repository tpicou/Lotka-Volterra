import Maths.LotkaVolterraRelayReduction.CatalogueWeights

/-! A different strictly positive source persistence weighting fails after the same deletion. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue.Sample2088412
open WeightMargin

/-- Equivalent up to scaling to adding 1/10000 to the weight of original species 2. -/
def alteredWeight (i : Fin 5) : ℚ := 10000 * source1.weight i + if i = 1 then 1 else 0

private def alteredRow (T : Finset (Fin 5)) : Row 5 :=
  ⟨source1.reject T, fun i => if i ∈ T then
    if source1.reject T then source1.dual T i
    else 10000 * source1.dual T i + if i = 1 then 1 else 0
    else 0⟩

theorem altered_lower : Lower source1 alteredWeight :=
  lower_of_rows _ _ alteredRow (by decide +kernel)

def retainedWeight (i : Fin 4) : ℚ := alteredWeight ((liftSlot 0).succAbove i)

theorem altered_source_certificate :
    (∀ i ∈ source1.target, 0 < alteredWeight i) ∧ alteredWeight source1.loser = 0 ∧
    SelectivePersistence.FaceWeights (fun i j => (source1.A i j : ℝ)) (fun i => (source1.r i : ℝ))
      source1.target (fun i => (alteredWeight i : ℝ)) :=
  ⟨by decide +kernel, by decide +kernel, face_weights _ _ (by decide +kernel) altered_lower⟩

theorem altered_origin_value :
    (∑ i : reduced1.target, retainedWeight i * reduced1.r i) = (-2390 : ℚ) := by decide +kernel

theorem altered_reduced_fails :
    ¬ SelectivePersistence.FaceWeights (fun i j => (reduced1.A i j : ℝ)) (fun i => (reduced1.r i : ℝ))
      reduced1.target (fun i => (retainedWeight i : ℝ)) := by
  intro hw
  have missing : ¬ reduced1.target ⊆ (∅ : Finset (Fin 4)) := by decide +kernel
  have h := hw ∅ missing (fun _ => 0) (by simp) (by simp)
  simp only [Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth, mul_zero, Finset.sum_const_zero, add_zero] at h
  have eqn : (∑ i : reduced1.target, (retainedWeight i : ℝ) * (reduced1.r i : ℝ)) = -2390 := by
    exact_mod_cast altered_origin_value
  linarith

end Maths.LotkaVolterraRelayReduction.Catalogue.Sample2088412
