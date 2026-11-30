import Maths.SixSpeciesClassification.CompactChainHyperspace

/-! Concrete return points of trajectories approaching compact sets. -/
namespace Maths.SixSpeciesClassification.CompactSetApproach
open Set Filter Function Topology
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem nonempty_of_approach {α : Type*} {l : Filter α} [l.NeBot]
    (u : α → X) (M : Set X) (h : Tendsto u l (𝓝ˢ M)) : M.Nonempty := by
  exact nhdsSet_neBot_iff.mp h.neBot

theorem limit_mem_of_approach {α : Type*} {l : Filter α} [l.NeBot]
    (u : α → X) (M : Set X) (hM : IsClosed M) (x : X)
    (approach : Tendsto u l (𝓝ˢ M)) (limit : Tendsto u l (𝓝 x)) : x ∈ M := by
  have tozero : Tendsto (fun y => Metric.infDist y M) (𝓝ˢ M) (𝓝 (0:ℝ)) := by
    simpa only [nhdsSet_singleton] using
      (Metric.continuous_infDist_pt M).tendsto_nhdsSet
        (s := M) (t := {(0:ℝ)}) (fun y hy => Metric.infDist_zero_of_mem hy)
  have hzero : Metric.infDist x M = 0 :=
    tendsto_nhds_unique ((Metric.continuous_infDist_pt M).continuousAt.tendsto.comp limit)
      (tozero.comp approach)
  have hm := (Metric.mem_closure_iff_infDist_zero (nonempty_of_approach u M approach)).mpr hzero
  rwa [hM.closure_eq] at hm

theorem exists_past_return [CompactSpace X] (p : ℝ → X) (M : Set X) (hM : IsClosed M)
    (approach : Tendsto p atBot (𝓝ˢ M)) :
    ∃ y ∈ M, ∃ times : ℕ → ℝ,
      Tendsto times atTop atBot ∧ Tendsto (p ∘ times) atTop (𝓝 y) := by
  obtain ⟨y,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => p (-(n:ℝ)))
  let times (n : ℕ) : ℝ := -(φ n:ℝ)
  have hdirection : Tendsto times atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hy := limit_mem_of_approach (p ∘ times) M hM y (approach.comp hdirection) hlim
  exact ⟨y,hy,times,hdirection,hlim⟩

theorem exists_future_return [CompactSpace X] (p : ℝ → X) (M : Set X) (hM : IsClosed M)
    (approach : Tendsto p atTop (𝓝ˢ M)) :
    ∃ y ∈ M, ∃ times : ℕ → ℝ,
      Tendsto times atTop atTop ∧ Tendsto (p ∘ times) atTop (𝓝 y) := by
  obtain ⟨y,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => p (n:ℝ))
  let times (n : ℕ) : ℝ := (φ n:ℝ)
  have hdirection : Tendsto times atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hy := limit_mem_of_approach (p ∘ times) M hM y (approach.comp hdirection) hlim
  exact ⟨y,hy,times,hdirection,hlim⟩

end
end Maths.SixSpeciesClassification.CompactSetApproach
