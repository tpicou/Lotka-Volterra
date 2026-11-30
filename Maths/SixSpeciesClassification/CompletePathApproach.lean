import Maths.SixSpeciesClassification.CompactOrbitLimits
import Maths.SixSpeciesClassification.CompactFlowHull

/-! Sampled endpoint convergence implies real-time endpoint convergence for
complete trajectories and compact forward-invariant resident sets. -/
namespace Maths.SixSpeciesClassification.CompletePathApproach
open Set Filter Function Topology
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem tendsto_nhdsSet_of_open {α : Type*} (p : α → X) (l : Filter α) (M : Set X)
    (approach : ∀ O, IsOpen O → M ⊆ O → ∀ᶠ t in l, p t ∈ O) :
    Tendsto p l (𝓝ˢ M) := by
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨O,hO,hMO,hOV⟩ := mem_nhdsSet_iff_exists.mp hV
  filter_upwards [approach O hO hMO] with t ht using hOV ht

theorem future_of_sampled (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (M : Set X) (hM : IsCompact M) (keep : ∀ t ≥ 0, MapsTo (F t) M M)
    (p : ℝ → X) (complete : ∀ t s, 0 ≤ s → F s (p t) = p (t+s))
    (sampled : Tendsto (fun n : ℕ => p (n:ℝ)) atTop (𝓝ˢ M)) :
    Tendsto p atTop (𝓝ˢ M) := by
  apply tendsto_nhdsSet_of_open
  intro O hO hMO
  obtain ⟨A,W,hA,hW,hTA,hMW,tube⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) hM (hO.preimage hF) (by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      exact hMO (keep s hs.1 hz))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sampled.eventually (hW.mem_nhdsSet.mpr hMW))
  refine eventually_atTop.mpr ⟨(N:ℝ),fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
  let n := ⌊t⌋₊
  have hNn : N ≤ n := Nat.le_floor ht
  have lower : (n:ℝ) ≤ t := Nat.floor_le ht0
  have upper : t < (n:ℝ)+1 := Nat.lt_floor_add_one t
  have hs : t-(n:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h := tube (a := (t-(n:ℝ),p (n:ℝ))) ⟨hTA hs,hN n hNn⟩
  change F (t-(n:ℝ)) (p (n:ℝ)) ∈ O at h
  rw [complete _ _ hs.1,add_sub_cancel] at h
  exact h

theorem past_of_sampled (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (M : Set X) (hM : IsCompact M) (keep : ∀ t ≥ 0, MapsTo (F t) M M)
    (p : ℝ → X) (complete : ∀ t s, 0 ≤ s → F s (p t) = p (t+s))
    (sampled : Tendsto (fun n : ℕ => p (-(n:ℝ))) atTop (𝓝ˢ M)) :
    Tendsto p atBot (𝓝ˢ M) := by
  apply tendsto_nhdsSet_of_open
  intro O hO hMO
  obtain ⟨A,W,hA,hW,hTA,hMW,tube⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) hM (hO.preimage hF) (by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      exact hMO (keep s hs.1 hz))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sampled.eventually (hW.mem_nhdsSet.mpr hMW))
  refine eventually_atBot.mpr ⟨-(N:ℝ),fun t ht => ?_⟩
  have ht0 : t ≤ 0 := ht.trans (neg_nonpos.mpr (Nat.cast_nonneg N))
  let n := ⌈-t⌉₊
  have lower : -t ≤ (n:ℝ) := Nat.le_ceil (-t)
  have upper : (n:ℝ) < -t+1 := Nat.ceil_lt_add_one (neg_nonneg.mpr ht0)
  have hNn : N ≤ n := by exact_mod_cast (show (N:ℝ) ≤ (n:ℝ) by linarith)
  have hs : t+(n:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h := tube (a := (t+(n:ℝ),p (-(n:ℝ)))) ⟨hTA hs,hN n hNn⟩
  change F (t+(n:ℝ)) (p (-(n:ℝ))) ∈ O at h
  rw [complete _ _ hs.1] at h
  convert h using 1
  congr 1
  ring

omit [TopologicalSpace X] in
theorem sampled_forward (F : ℝ → X → X) (p : ℝ → X)
    (complete : ∀ t s, 0 ≤ s → F s (p t) = p (t+s)) (n : ℕ) :
    p (n:ℝ) = (F 1)^[n] (p 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',← ih,complete _ _ zero_le_one]
    congr 1
    push_cast
    ring

end
end Maths.SixSpeciesClassification.CompletePathApproach
