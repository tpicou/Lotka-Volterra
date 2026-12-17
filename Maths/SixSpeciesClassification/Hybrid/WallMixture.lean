import Maths.SixSpeciesClassification.Hybrid.WallFacet

/-! Decompose an invariant law into formal face equilibria. A predicate
on the exact population support transfers to every positive-mass face.
No assertion about the topological support of the law is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallMixture
open Maths.Counterexample
open Filter MeasureTheory
open ResidentMeanBridge InvariantPhysicalMeans
open ProfileAFormalFaces (formalFace formalRate formalFace_unique_of_principal)
open scoped BoundedContinuousFunction

variable {B : Interaction} {r : State} {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem decompose (E : Phase B r X)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (μ : ProbabilityMeasure X)
    (inv : ∀ t ≥ 0, MeasurePreserving (E.F t) μ μ)
    (sat : ∀ i : Species,
      (∫ z, rateFunction B r E.v i z ∂(μ : Measure X)) ≤ 0)
    (P : Hybrid.Face → Prop)
    (allowed : ∀ᵐ z ∂(μ : Measure X), ∀ S, (∀ i, i ∈ S ↔ 0 < E.v i z) → P S) :
    ∃ w : Hybrid.Face → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S = 1) ∧
      (∀ S, 0 < w S → feasible B r S ∧ P S) ∧
      ∀ i : Species, (∑ S, w S * rate B r S i) ≤ 0 := by
  classical
  let w := weight μ E.v
  obtain ⟨nn,total,res,means⟩ := finite_physical_mean_decomposition
    μ E.v E.F E.continuous E.zero (fun t ht => inv t ht.1)
    B r (fun _ => 1) (fun _ => zero_lt_one) E.nn
    (fun i x t ht => by simpa only [one_mul,rateFunction_apply] using E.ode i x t ht.1)
  have eq (S : Hybrid.Face) (h : 0 < w S) : faceMean μ E.v S = formalFace B r S :=
    formalFace_unique_of_principal B r principal S _ (res S h).2
      (fun i hi => ((res S h).1 i hi).2)
  refine ⟨w,nn,total,?_,?_⟩
  · intro S h
    constructor
    · intro i hi
      rw [← eq S h]
      exact ((res S h).1 i hi).1
    · by_contra absent
      have noCell : (μ : Measure X) ((supportPartition E.v).cell S) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [allowed] with z hz
        exact fun cell => absent (hz S cell)
      exact h.ne' (by simp [w,weight,noCell])
  · intro i
    change (∑ S, w S * formalRate B r S i) ≤ 0
    have recombine := means i
    simp only [one_mul] at recombine
    have avg := sat i
    simp only [rateFunction_apply] at avg
    rw [recombine] at avg
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) avg
    intro S _
    by_cases h : 0 < w S
    · rw [eq S h]
      rfl
    · have hz : weight μ E.v S = 0 := le_antisymm (le_of_not_gt h) (nn S)
      simp only [w,hz,zero_mul]

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let decl := ``decompose
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.WallMixture
