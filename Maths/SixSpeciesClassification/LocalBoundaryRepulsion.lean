import Maths.SixSpeciesClassification.BoundaryRepulsion

/-! Positive growth near one compact component excludes positive orbits
approaching that component. The weights may be chosen for that component.
No Morse decomposition or uniform persistence theorem is asserted here. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.LocalBoundaryRepulsion
noncomputable section

/-- A bounded positive sequence cannot expand by a fixed factor bigger
than one at every sufficiently late step. -/
theorem bounded_sequence_no_eventual_expansion (v : ℕ → ℝ)
    (positive : ∀ n, 0 < v n) (bounded : ∃ C, ∀ n, v n ≤ C)
    {q : ℝ} (hq : 1 < q) :
    ¬ ∀ᶠ n : ℕ in atTop, q * v n ≤ v (n+1) := by
  intro expanding
  obtain ⟨N,hN⟩ := eventually_atTop.mp expanding
  obtain ⟨C,hC⟩ := bounded
  have geometric (n : ℕ) : q^n * v N ≤ v (N+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        q^(n+1) * v N = q * (q^n * v N) := by ring
        _ ≤ q * v (N+n) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ v (N+(n+1)) := by simpa [Nat.add_assoc] using hN (N+n) (by omega)
  have grows : Tendsto (fun n : ℕ => q^n * v N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const (positive N)
  obtain ⟨n,hn⟩ := (grows.eventually_gt_atTop C).exists
  exact hn.not_ge ((geometric n).trans (hC (N+n)))

/-- A continuous return multiplier strictly bigger than one on a compact
set rules out approach to that set by an orbit with positive abundance.
Invariance of the compact set is not needed for this local exclusion. -/
theorem not_tendsto_iterates_of_expansion {X : Type*}
    [TopologicalSpace X] [CompactSpace X]
    (F : X → X) (V a : X → ℝ) (hV : Continuous V) (ha : Continuous a)
    (positive : ∀ x, 0 < a x) (evolve : ∀ x, V (F x) = a x * V x)
    {M : Set X} (hM : IsCompact M) (expand : ∀ x ∈ M, 1 < a x)
    (x : X) (hx : 0 < V x) :
    ¬ Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝ˢ M) := by
  intro approach
  obtain ⟨c,hc,hbound⟩ := hM.exists_forall_le' ha.continuousOn expand
  let q := (c+1)/2
  have hq : 1 < q := by dsimp [q]; linarith
  have near : {y | q < a y} ∈ 𝓝ˢ M :=
    (isOpen_lt continuous_const ha).mem_nhdsSet.mpr (by
      intro y hy
      have := hbound y hy
      change q < a y
      dsimp [q]
      linarith)
  have orbit_positive (n : ℕ) : 0 < V (F^[n] x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [iterate_succ_apply', evolve]
      exact mul_pos (positive _) ih
  obtain ⟨C,hC⟩ := (isCompact_range hV).bddAbove
  apply bounded_sequence_no_eventual_expansion (fun n => V (F^[n] x))
    orbit_positive ⟨C,fun n => hC (mem_range_self _)⟩ hq
  filter_upwards [approach.eventually near] with n hn
  rw [iterate_succ_apply', evolve]
  exact mul_le_mul_of_nonneg_right hn.le (orbit_positive n).le

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A positive finite growth block on one compact set excludes approach
by any orbit with positive initial multiplicative abundance. This local
statement makes no assertion about other boundary components. -/
theorem not_tendsto_of_positive_block (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (V : X → ℝ) (hV : Continuous V) (g : X →ᵇ ℝ)
    (evolve : ∀ t ≥ 0, ∀ x, V (F t x) = V x *
      Real.exp (∫ s in (0:ℝ)..t, g (F s x)))
    {M : Set X} (hM : IsCompact M) {T : ℝ} (hT : 0 < T)
    (block : ∀ z ∈ M, 0 < ∫ t in (0:ℝ)..T, g (F t z))
    (x : X) (hx : 0 < V x) :
    ¬ Tendsto (fun t : ℝ => F t x) atTop (𝓝ˢ M) := by
  intro approach
  let a := fun z => Real.exp (∫ t in (0:ℝ)..T, g (F t z))
  have ha : Continuous a := Real.continuous_exp.comp
    (BoundaryRepulsion.continuous_orbit_integral F hF g g.continuous hT.le)
  have iteration : ∀ n : ℕ, (F T)^[n] x = F ((n:ℝ)*T) x := by
    intro n
    induction n with
    | zero => simpa using (h0 x).symm
    | succ n ih =>
      rw [iterate_succ_apply', ih, hadd T hT.le _ (by positivity),
        Nat.cast_add, Nat.cast_one]
      congr 1
      ring
  apply not_tendsto_iterates_of_expansion (F T) V a hV ha
    (fun _ => Real.exp_pos _)
    (fun z => by simpa [a,mul_comm] using evolve T hT.le z) hM
    (fun z hz => Real.one_lt_exp_iff.mpr (block z hz)) x hx
  have times : Tendsto (fun n : ℕ => (n:ℝ)*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  simpa only [iteration, Function.comp_def] using approach.comp times

/-- The population equations themselves supply the exact multiplier.
Natural weights, including the strictly positive choices used for a local
boundary component, suffice. No component invariance is assumed or needed. -/
theorem monomial_not_tendsto_of_positive_block {ι : Type*} [Fintype ι]
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (q : ι → ℕ) (v g : ι → X →ᵇ ℝ)
    (hode : ∀ i x, ∀ t > 0, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * g i (F t x)) t)
    {M : Set X} (hM : IsCompact M) {T : ℝ} (hT : 0 < T)
    (block : ∀ z ∈ M, 0 < ∫ t in (0:ℝ)..T, ∑ i, (q i:ℝ)*g i (F t z))
    (x : X) (hx : ∀ i, 0 < v i x) :
    ¬ Tendsto (fun t : ℝ => F t x) atTop (𝓝ˢ M) := by
  let V := fun z => ∏ i, v i z ^ q i
  let G : X →ᵇ ℝ := ∑ i, (q i:ℝ) • g i
  have hV : Continuous V := continuous_finsetProd _ (fun i _ => (v i).continuous.pow (q i))
  have hG (z : X) : G z = ∑ i, (q i:ℝ)*g i z := by simp [G]
  apply not_tendsto_of_positive_block F hF h0 hadd V hV G
    (fun t ht z => ?_) hM hT (by simpa only [hG] using block) x
    (Finset.prod_pos (fun i _ => pow_pos (hx i) _))
  have path (i : ι) : Continuous fun t => v i (F t z) :=
    (v i).continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
  have rates (i : ι) : Continuous fun t => g i (F t z) :=
    (g i).continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
  simpa only [V,h0,hG] using TerminalTrap.monomial_evolution q
    (fun i t => v i (F t z)) (fun i t => g i (F t z)) path rates ht
    (fun i t ht => hode i z t ht.1)

end
end Maths.SixSpeciesClassification.LocalBoundaryRepulsion
