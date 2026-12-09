import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic.Linarith

/-! A compactness argument for the passage from boundary attraction to interior
attraction at discrete sampling times. The boundary assumptions are restricted
to the zero set of a scalar observable. Interior trapping is a conclusion.
Adapted from the public BoundaryTransfer and Attraction modules at commit 7260b21. -/

open Set Filter Function Topology

namespace RelayChain.AttractorTransfer

variable {E : Type*} [TopologicalSpace E]

private theorem small_sublevel {K O : Set E} (hK : IsCompact K) (hO : IsOpen O)
    {P : E → ℝ} (hP : Continuous P) (hn : ∀ x ∈ K, 0 ≤ P x)
    (hz : ∀ x ∈ K, P x = 0 → x ∈ O) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, P x < d → x ∈ O := by
  by_cases h : (K ∩ Oᶜ).Nonempty
  · obtain ⟨a, ha, hmin⟩ :=
      (hK.inter_right hO.isClosed_compl).exists_isMinOn h hP.continuousOn
    have hp : 0 < P a := lt_of_le_of_ne (hn a ha.1)
      (fun he => ha.2 (hz a ha.1 he.symm))
    refine ⟨P a, hp, ?_⟩
    intro x hx hd
    by_contra ho
    exact hd.not_ge (hmin (show x ∈ K ∩ Oᶜ from ⟨hx, ho⟩))
  · exact ⟨1, zero_lt_one, fun x hx _ => by
      by_contra ho
      exact h ⟨x, hx, ho⟩⟩

/-- Suppose the sampled map sends the zero set in a compact block into the
block's interior, uniformly attracts that zero set to G, and contracts the
observable on a neighborhood of the zero set in the block. It then uniformly
attracts an open neighborhood of G in the full space. -/
theorem sampled_boundary_transfer {F : E → E} (hF : Continuous F)
    {K G : Set E} (hK : IsCompact K) (hG : G ⊆ interior K)
    {P : E → ℝ} (hP : Continuous P) (hn : ∀ x ∈ K, 0 ≤ P x)
    (hzero : ∀ x ∈ G, P x = 0)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {V : Set E} (hV : IsOpen V) (hKV : ∀ x ∈ K, P x = 0 → x ∈ V)
    (hc : ∀ x ∈ K, x ∈ V → P (F x) ≤ q * P x)
    (hreturn : ∀ x ∈ K, P x = 0 → F x ∈ interior K)
    (hboundary : ∀ O : Set E, IsOpen O → G ⊆ O →
      ∃ n : ℕ, ∀ x ∈ K, P x = 0 → F^[n] x ∈ O) :
    ∃ W : Set E, IsOpen W ∧ G ⊆ W ∧
      ∀ O : Set E, IsOpen O → G ⊆ O →
        ∀ᶠ n : ℕ in atTop, ∀ x ∈ W, F^[n] x ∈ O := by
  obtain ⟨d, hd, hstep⟩ := small_sublevel hK (hV.inter (isOpen_interior.preimage hF)) hP hn
    (fun x hx h => ⟨hKV x hx h, hreturn x hx h⟩)
  let W := interior K ∩ P ⁻¹' Iio d
  refine ⟨W, isOpen_interior.inter (isOpen_Iio.preimage hP), ?_, ?_⟩
  · intro x hx
    exact ⟨hG hx, show P x < d by rw [hzero x hx]; exact hd⟩
  · intro O hO hGO
    obtain ⟨m, hm⟩ := hboundary O hO hGO
    obtain ⟨e, he, htarget⟩ := small_sublevel hK (hO.preimage (hF.iterate m)) hP hn hm
    have horbit (x : E) (hx : x ∈ W) (n : ℕ) :
        F^[n] x ∈ W ∧ P (F^[n] x) ≤ q^n * P x := by
      induction n with
      | zero => simpa using And.intro hx (le_refl (P x))
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hk : F^[n] x ∈ K := interior_subset ih.1.1
        have hloc := hstep _ hk ih.1.2
        have hc' := hc _ hk hloc.1
        refine ⟨⟨hloc.2, ?_⟩, ?_⟩
        · exact lt_of_le_of_lt (hc'.trans (mul_le_of_le_one_left (hn _ hk) hq'.le)) ih.1.2
        · simpa only [pow_succ', mul_assoc] using
            hc'.trans (mul_le_mul_of_nonneg_left ih.2 hq)
    have decay : Tendsto (fun n : ℕ => q^n * d) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const d
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp decay).2 e he)
    refine eventually_atTop.mpr ⟨m+N, ?_⟩
    intro n hmn x hx
    have hmn' : m ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn'
    rw [Function.iterate_add_apply]
    have hy := horbit x hx k
    apply htarget _ (interior_subset hy.1.1)
    exact lt_of_le_of_lt (hy.2.trans <| mul_le_mul_of_nonneg_left
      (show P x ≤ d from le_of_lt hx.2) (pow_nonneg hq _)) (hN k (by omega))

/-- Uniform attraction on the zero set, combined with strict contraction of P
near a compact invariant G, gives uniform full-space attraction at multiples
of a positive sampling period. Both the trapping block and period are constructed. -/
theorem boundary_attractor_of_contraction [LocallyCompactSpace E]
    {F : E → E} (hF : Continuous F) {G : Set E} (hG : IsCompact G)
    (hi : MapsTo F G G) {P : E → ℝ} (hP : Continuous P) (hn : ∀ x, 0 ≤ P x)
    (hz : ∀ x ∈ G, P x = 0) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {U : Set E} (hU : IsOpen U) (hGU : G ⊆ U) (hc : ∀ x ∈ U, P (F x) ≤ q * P x)
    {B : Set E} (hB : IsOpen B) (hGB : G ⊆ B)
    (hboundary : ∀ O : Set E, IsOpen O → G ⊆ O →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ B, P x = 0 → F^[n] x ∈ O) :
    ∃ m : ℕ, 0 < m ∧ ∃ W : Set E, IsOpen W ∧ G ⊆ W ∧
      ∀ O : Set E, IsOpen O → G ⊆ O →
        ∀ᶠ n : ℕ in atTop, ∀ x ∈ W, (F^[m])^[n] x ∈ O := by
  classical
  let tube (m : ℕ) : Set E := ⋂ j : Fin m, (F^[j.val]) ⁻¹' U
  have hopen (m : ℕ) : IsOpen (tube m) :=
    isOpen_iInter_of_finite fun j => hU.preimage (hF.iterate j.val)
  have htube (m : ℕ) : G ⊆ tube m := fun x hx =>
    mem_iInter.mpr fun j => hGU (hi.iterate j.val hx)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hboundary U hU hGU)
  obtain ⟨K, hK, hGK, hKS⟩ := exists_compact_between hG ((hopen N).inter hB)
    (subset_inter (htube N) hGB)
  have stays (x : E) (hx : x ∈ K) (hpx : P x = 0) (j : ℕ) : F^[j] x ∈ U := by
    obtain ⟨hxN, hxB⟩ := hKS hx
    by_cases hj : j < N
    · exact mem_iInter.mp hxN ⟨j, hj⟩
    · exact hN j (by omega) x hxB hpx
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hboundary _ isOpen_interior hGK)
  let m := L + 1
  have hml : L ≤ m := Nat.le_succ L
  have hm : 0 < m := Nat.zero_lt_succ _
  refine ⟨m, hm, sampled_boundary_transfer (hF.iterate m) hK hGK hP (fun x _ => hn x)
    hz (pow_nonneg hq m) (pow_lt_one₀ hq hq' (Nat.ne_of_gt hm)) (hopen m) ?_ ?_ ?_ ?_⟩
  · intro x hx hpx
    exact mem_iInter.mpr fun j => stays x hx hpx j.val
  · intro x _ hx
    have bound (j : ℕ) (hj : j ≤ m) : P (F^[j] x) ≤ q^j * P x := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (hc _ (mem_iInter.mp hx ⟨j, by omega⟩)).trans
          (mul_le_mul_of_nonneg_left (ih (by omega)) hq)
    exact bound m le_rfl
  · intro x hx hpx
    exact hL m hml x (hKS hx).2 hpx
  · intro O hO hGO
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hboundary O hO hGO)
    refine ⟨k, fun x hx hpx => ?_⟩
    rw [← Function.iterate_mul]
    exact hk _ (by nlinarith [Nat.mul_le_mul_right k hm]) _ (hKS hx).2 hpx


/-- Sampled uniform attraction of a compact invariant set lifts to uniform
attraction through all forward real times. The flow laws are imposed only at
nonnegative times. The ambient real-time map may be a continuous extension
of a semiflow, for example by composing time with max(t,0). -/
theorem continuous_time_of_sampled_attraction {E : Type*} [TopologicalSpace E]
    (flow : E → ℝ → E) (hc : Continuous (Function.uncurry flow))
    (hz : ∀ x, flow x 0 = x)
    (ha : ∀ x a b, 0 ≤ a → 0 ≤ b → flow x (a+b) = flow (flow x a) b)
    {G W : Set E} (hG : IsCompact G) (hinv : ∀ x ∈ G, ∀ t, 0 ≤ t → flow x t ∈ G)
    {T : ℝ} (hT : 0 < T)
    (hsamp : ∀ V : Set E, IsOpen V → G ⊆ V →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ W, (fun z => flow z T)^[n] x ∈ V) :
    ∀ O : Set E, IsOpen O → G ⊆ O → ∀ᶠ t : ℝ in atTop, ∀ x ∈ W, flow x t ∈ O := by
  intro O hO hGO
  obtain ⟨V, D, hV, _, hGV, hD, hVD⟩ := generalized_tube_lemma hG
    (isCompact_Icc (a := (0:ℝ)) (b := T)) (hO.preimage hc)
    (fun p hp => hGO (hinv p.1 hp.1 p.2 hp.2.1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsamp V hV hGV)
  apply eventually_atTop.mpr
  refine ⟨(N : ℝ)*T, ?_⟩
  intro t ht x hx
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) hT.le).trans ht
  let n : ℕ := ⌊t/T⌋₊
  have hn : N ≤ n := by
    simpa [n] using Nat.floor_mono ((le_div_iff₀ hT).2 ht)
  have hnt : (n : ℝ)*T ≤ t := (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg ht0 hT.le))
  have hs : t - (n : ℝ)*T ∈ Icc 0 T := by
    have hhigh := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (t/T))
    change t < ((n:ℝ)+1)*T at hhigh
    rw [add_mul, one_mul] at hhigh
    exact ⟨sub_nonneg.mpr hnt, by linarith⟩
  have hit (m : ℕ) : flow x ((m:ℝ)*T) = (fun z => flow z T)^[m] x := by
    induction m with
    | zero => simp [hz]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ha _ _ _ (mul_nonneg (Nat.cast_nonneg _) hT.le) hT.le,
        ih, Function.iterate_succ_apply']
  have hstep := @hVD ((flow x ((n:ℝ)*T)), t - (n:ℝ)*T)
    ⟨by rw [hit]; exact hN n hn x hx, hD hs⟩
  change flow (flow x ((n:ℝ)*T)) (t-(n:ℝ)*T) ∈ O at hstep
  have htadd : (n:ℝ)*T + (t - (n:ℝ)*T) = t := by ring
  rw [← ha _ _ _ (mul_nonneg (Nat.cast_nonneg _) hT.le) hs.1, htadd] at hstep
  exact hstep

/-- Uniform attraction of an open neighborhood, continuity for bounded times,
and invariance give Lyapunov stability as well. -/
theorem stable_of_uniform_attraction {E : Type*} [TopologicalSpace E]
    (flow : E → ℝ → E) (hc : Continuous (Function.uncurry flow))
    {G W : Set E} (hG : IsCompact G) (hW : IsOpen W) (hGW : G ⊆ W)
    (hinv : ∀ x ∈ G, ∀ t, 0 ≤ t → flow x t ∈ G)
    (hattr : ∀ O : Set E, IsOpen O → G ⊆ O →
      ∀ᶠ t : ℝ in atTop, ∀ x ∈ W, flow x t ∈ O) :
    ∀ O : Set E, IsOpen O → G ⊆ O →
      ∃ V : Set E, IsOpen V ∧ G ⊆ V ∧ ∀ x ∈ V, ∀ t, 0 ≤ t → flow x t ∈ O := by
  intro O hO hGO
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hattr O hO hGO)
  obtain ⟨V, D, hV, _, hGV, hD, hVD⟩ := generalized_tube_lemma hG
    (isCompact_Icc (a := (0:ℝ)) (b := T)) (hO.preimage hc)
    (fun p hp => hGO (hinv p.1 hp.1 p.2 hp.2.1))
  refine ⟨V ∩ W, hV.inter hW, fun x hx => ⟨hGV hx, hGW hx⟩, ?_⟩
  intro x hx t ht
  by_cases h : t ≤ T
  · exact @hVD (x,t) ⟨hx.1, hD ⟨ht,h⟩⟩
  · exact hT t (le_of_not_ge h) x hx.2


end RelayChain.AttractorTransfer
