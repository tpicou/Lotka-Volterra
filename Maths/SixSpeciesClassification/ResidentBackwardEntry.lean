import Maths.SixSpeciesClassification.BackwardEntry
import Maths.SixSpeciesClassification.ProfileAResidentFlowAttractor

/-! Actual feasible-face past-return exclusion, including arbitrary real
return times rather than only multiples of the sampling period. -/
open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.ResidentBackwardEntry
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
noncomputable section

/-- Uniform attraction of sampled core images upgrades to uniform
continuous-time attraction into the compact flow hull. -/
theorem uniform_core_attraction {X : Type*} [TopologicalSpace X]
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    {T : ℝ} (hT : 0 < T) {C M : Set X} (hM : IsCompact M)
    (sampled : ∀ W, IsOpen W → M ⊆ W → ∀ᶠ n : ℕ in atTop, (F T)^[n] '' C ⊆ W)
    {O : Set X} (hO : IsOpen O) (contains : CompactFlowHull.hull F T M ⊆ O) :
    ∀ᶠ t : ℝ in atTop, ∀ z ∈ C, F t z ∈ O := by
  obtain ⟨A,W,hA,hW,hTA,hMW,tube⟩ := generalized_tube_lemma isCompact_Icc hM
    (hO.preimage hF) (by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      exact contains ⟨s,hs,z,hz,rfl⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sampled W hW hMW)
  refine eventually_atTop.mpr ⟨(N:ℝ)*T,fun t ht z hz => ?_⟩
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg N) hT.le) ht
  let n := ⌊t/T⌋₊
  have hNn : N ≤ n := Nat.le_floor ((le_div_iff₀ hT).mpr ht)
  have lower : (n:ℝ)*T ≤ t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht0 hT.le))
  have upper : t < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
  have hu : t-(n:ℝ)*T ∈ Icc (0:ℝ) T := ⟨by linarith,by nlinarith⟩
  have image : (t-(n:ℝ)*T,F ((n:ℝ)*T) z) ∈ Function.uncurry F ⁻¹' O :=
    tube ⟨hTA hu,hN n hNn ⟨z,hz,CompactFlowHull.iterate_step F h0 hadd hT.le z n⟩⟩
  change F (t-(n:ℝ)*T) (F ((n:ℝ)*T) z) ∈ O at image
  rwa [hadd _ hu.1 _ (mul_nonneg (Nat.cast_nonneg n) hT.le),add_sub_cancel] at image

/-- A past limit point in the basin of the sampled trapping core puts the
current point of a complete trajectory in the actual continuous-time hull. -/
theorem mem_hull_of_past_entry {X : Type*} [TopologicalSpace X] [T2Space X]
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    {T : ℝ} (hT : 0 < T) {C M : Set X} (hM : IsCompact M)
    (sampled : ∀ W, IsOpen W → M ⊆ W → ∀ᶠ n : ℕ in atTop, (F T)^[n] '' C ⊆ W)
    (path : ℝ → X) (complete : ∀ t s, 0 ≤ s → F s (path t) = path (t+s))
    (times : ℕ → ℝ) (remote : Tendsto times atTop atBot) (y : X)
    (returns : Tendsto (fun n => path (times n)) atTop (𝓝 y))
    (s : ℝ) (hs : 0 ≤ s) (entry : F s y ∈ interior C) :
    path 0 ∈ CompactFlowHull.hull F T M := by
  by_contra outside
  let O : Set X := {path 0}ᶜ
  have hO : IsOpen O := isClosed_singleton.isOpen_compl
  have contains : CompactFlowHull.hull F T M ⊆ O := by
    intro z hz heq
    have he : z = path 0 := heq
    exact outside (he ▸ hz)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (uniform_core_attraction F hF h0 hadd hT hM sampled hO contains)
  have enters : ∀ᶠ n : ℕ in atTop, F s (path (times n)) ∈ C :=
    ((hF.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp returns).eventually
      (mem_of_superset (isOpen_interior.mem_nhds entry) interior_subset)
  have far : ∀ᶠ n : ℕ in atTop, times n ≤ -max R 0-s :=
    remote.eventually (eventually_le_atBot _)
  obtain ⟨n,hn,hentry⟩ := (far.and enters).exists
  have elapsed : R ≤ -(times n+s) := by linarith [le_max_left R 0]
  have nonnegative : 0 ≤ -(times n+s) := by linarith [le_max_right R 0]
  have hc : path (times n+s) ∈ C := by rwa [complete _ _ hs] at hentry
  have member := hR (-(times n+s)) elapsed (path (times n+s)) hc
  rw [complete _ _ nonnegative,add_neg_cancel] at member
  exact member rfl

/-- In the actual feasible resident face, every positive past return point
forces the present point into its constructed resident attractor. The
trapping-entry premise is discharged by the actual attractor data. -/
theorem actual_past_return (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face)
    (D : ProfileAResidentFlowAttractor.Data U S (ClosedFaceFlow.flow B r U model S))
    (path : ℝ → ClosedFaceFlow.Space U S)
    (complete : ∀ t s, 0 ≤ s → ClosedFaceFlow.flow B r U model S s (path t) = path (t+s))
    (times : ℕ → ℝ) (remote : Tendsto times atTop atBot)
    (y : ClosedFaceFlow.Space U S) (positive : ∀ i ∈ S, 0 < y.val.val i)
    (returns : Tendsto (fun n => path (times n)) atTop (𝓝 y)) :
    path 0 ∈ D.residentSet := by
  let F := ClosedFaceFlow.flow B r U model S
  obtain ⟨N,hN⟩ := D.sampled.enters_core y positive
  have entry : F (((N+1:ℕ):ℝ)*D.sampled.step) y ∈ interior D.sampled.core := by
    rw [← CompactFlowHull.iterate_step F (ClosedFaceFlow.flow_zero B r U model S)
      (ClosedFaceFlow.flow_add B r U model S) D.sampled.step_pos.le y (N+1),iterate_succ_apply']
    exact D.sampled.strict_trapping ⟨_,hN N le_rfl,rfl⟩
  rw [D.hull_eq]
  exact mem_hull_of_past_entry F (ClosedFaceFlow.continuous_flow B r U model S)
    (ClosedFaceFlow.flow_zero B r U model S) (ClosedFaceFlow.flow_add B r U model S)
    D.sampled.step_pos D.sampled.compact_residentSet D.sampled.attracts_core
    path complete times remote y returns (((N+1:ℕ):ℝ)*D.sampled.step)
    (mul_nonneg (Nat.cast_nonneg _) D.sampled.step_pos.le) entry

/-- The contrapositive used by proper-face induction: a complete orbit
outside the feasible resident attractor has no interior past return point. -/
theorem no_interior_past_return (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face)
    (D : ProfileAResidentFlowAttractor.Data U S (ClosedFaceFlow.flow B r U model S))
    (path : ℝ → ClosedFaceFlow.Space U S)
    (complete : ∀ t s, 0 ≤ s → ClosedFaceFlow.flow B r U model S s (path t) = path (t+s))
    (outside : path 0 ∉ D.residentSet)
    (times : ℕ → ℝ) (remote : Tendsto times atTop atBot)
    (y : ClosedFaceFlow.Space U S) (positive : ∀ i ∈ S, 0 < y.val.val i) :
    ¬ Tendsto (fun n => path (times n)) atTop (𝓝 y) :=
  fun returns => outside (actual_past_return B r U model S D path complete times remote y positive returns)

end
end Maths.SixSpeciesClassification.ResidentBackwardEntry
