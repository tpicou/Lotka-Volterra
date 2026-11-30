import Maths.SixSpeciesClassification.BoundaryRepulsion

/-! The flow hull over one sampling interval turns a compact invariant
set of a sampled semiflow into a compact set invariant at every
nonnegative real time. Global backward flow maps are not assumed. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.CompactFlowHull
noncomputable section

variable {X : Type*}

def hull (F : ℝ → X → X) (T : ℝ) (M : Set X) : Set X := image2 F (Icc 0 T) M

theorem iterate_step (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    {T : ℝ} (hT : 0 ≤ T) (x : X) (n : ℕ) :
    (F T)^[n] x = F ((n:ℝ)*T) x := by
  induction n with
  | zero => simpa using (h0 x).symm
  | succ n ih =>
    rw [iterate_succ_apply',ih,hadd T hT _ (mul_nonneg (Nat.cast_nonneg n) hT)]
    congr 1
    push_cast
    ring

theorem sampled_images (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    {T : ℝ} (hT : 0 ≤ T) {M : Set X} (step : F T '' M = M) (n : ℕ) :
    F ((n:ℝ)*T) '' M = M := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have heq : F (((n+1:ℕ):ℝ)*T) = F T ∘ F ((n:ℝ)*T) := by
      funext x
      change F (((n+1:ℕ):ℝ)*T) x = F T (F ((n:ℝ)*T) x)
      rw [hadd T hT _ (mul_nonneg (Nat.cast_nonneg n) hT)]
      congr 1
      push_cast
      ring
    rw [heq,image_comp,ih,step]

theorem forward_invariant (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    {T : ℝ} (hT : 0 < T) {M : Set X} (step : F T '' M = M)
    (t : ℝ) (ht : 0 ≤ t) : MapsTo (F t) (hull F T M) (hull F T M) := by
  rintro _ ⟨s,hs,x,hx,rfl⟩
  let n := ⌊(s+t)/T⌋₊
  let u := s+t-(n:ℝ)*T
  have hst : 0 ≤ s+t := add_nonneg hs.1 ht
  have lower : (n:ℝ)*T ≤ s+t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hst hT.le))
  have upper : s+t < ((n:ℝ)+1)*T :=
    (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one ((s+t)/T))
  have hu : u ∈ Icc (0:ℝ) T := ⟨by dsimp [u]; linarith,by dsimp [u]; nlinarith⟩
  have hnx : F ((n:ℝ)*T) x ∈ M := by
    rw [← sampled_images F h0 hadd hT.le step n]
    exact ⟨x,hx,rfl⟩
  refine ⟨u,hu,F ((n:ℝ)*T) x,hnx,?_⟩
  rw [hadd u hu.1 _ (mul_nonneg (Nat.cast_nonneg n) hT.le),hadd t ht s hs.1]
  congr 1
  dsimp [u]
  ring

theorem invariant (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    {T : ℝ} (hT : 0 < T) {M : Set X} (step : F T '' M = M)
    (t : ℝ) (ht : 0 ≤ t) : F t '' hull F T M = hull F T M := by
  have step_hull : F T '' hull F T M = hull F T M := by
    apply Subset.antisymm
    · exact (forward_invariant F h0 hadd hT step T hT.le).image_subset
    · rintro _ ⟨s,hs,x,hx,rfl⟩
      have hpre : x ∈ F T '' M := by rwa [step]
      obtain ⟨z,hz,hzx⟩ := hpre
      refine ⟨F s z,⟨s,hs,z,hz,rfl⟩,?_⟩
      rw [hadd T hT.le s hs.1,← add_comm T s,← hadd s hs.1 T hT.le,hzx]
  apply Subset.antisymm
  · exact (forward_invariant F h0 hadd hT step t ht).image_subset
  · intro y hy
    let n := ⌈t/T⌉₊
    have htime : t ≤ (n:ℝ)*T := (div_le_iff₀ hT).mp (Nat.le_ceil (t/T))
    have hpre : y ∈ F ((n:ℝ)*T) '' hull F T M := by
      rwa [sampled_images F h0 hadd hT.le step_hull n]
    obtain ⟨x,hx,hxy⟩ := hpre
    refine ⟨F ((n:ℝ)*T-t) x,
      forward_invariant F h0 hadd hT step _ (sub_nonneg.mpr htime) hx,?_⟩
    rw [hadd t ht _ (sub_nonneg.mpr htime),sub_add_cancel,hxy]

variable [TopologicalSpace X]

theorem compact (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (T : ℝ) {M : Set X} (hM : IsCompact M) : IsCompact (hull F T M) := by
  simpa only [hull,image_uncurry_prod] using (isCompact_Icc.prod hM).image hF

/-- Attraction of a sampled orbit to a compact set gives real-time
attraction to its one-interval flow hull. -/
theorem attracts (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    {T : ℝ} (hT : 0 < T) {M : Set X} (hM : IsCompact M) (x : X)
    (sampled : ∀ O, IsOpen O → M ⊆ O → ∀ᶠ n : ℕ in atTop, F ((n:ℝ)*T) x ∈ O)
    {O : Set X} (hO : IsOpen O) (contains : hull F T M ⊆ O) :
    ∀ᶠ t : ℝ in atTop, F t x ∈ O := by
  obtain ⟨A,W,hA,hW,hTA,hMW,tube⟩ := generalized_tube_lemma isCompact_Icc hM
    (hO.preimage hF) (by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      exact contains ⟨s,hs,z,hz,rfl⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sampled W hW hMW)
  refine eventually_atTop.mpr ⟨(N:ℝ)*T,fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg N) hT.le) ht
  let n := ⌊t/T⌋₊
  have hNn : N ≤ n := Nat.le_floor ((le_div_iff₀ hT).mpr ht)
  have lower : (n:ℝ)*T ≤ t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht0 hT.le))
  have upper : t < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
  have hu : t-(n:ℝ)*T ∈ Icc (0:ℝ) T := ⟨by linarith,by nlinarith⟩
  have image : (t-(n:ℝ)*T,F ((n:ℝ)*T) x) ∈ Function.uncurry F ⁻¹' O :=
    tube ⟨hTA hu,hN n hNn⟩
  change F (t-(n:ℝ)*T) (F ((n:ℝ)*T) x) ∈ O at image
  rwa [hadd _ hu.1 _ (mul_nonneg (Nat.cast_nonneg n) hT.le),add_sub_cancel] at image

omit [TopologicalSpace X] in
theorem nonempty (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x)
    {T : ℝ} (hT : 0 ≤ T) {M : Set X} (hM : M.Nonempty) : (hull F T M).Nonempty := by
  obtain ⟨x,hx⟩ := hM
  exact ⟨x,0,⟨le_rfl,hT⟩,x,hx,h0 x⟩

end
end Maths.SixSpeciesClassification.CompactFlowHull
