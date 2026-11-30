import Maths.SixSpeciesClassification.BoundaryRepulsion
import Mathlib.Data.Nat.Find

/-! A compactness upgrade from uniform weak persistence to uniform
eventual persistence. No boundary decomposition or persistence conclusion
is assumed: the input only requires each positive orbit to cross one
common positive level at some time. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.CompactPersistence
noncomputable section

/-- Bounded return times from the entry band prevent arbitrarily deep
excursions below a level once that level has first been crossed. -/
theorem sequence_lower_bound (v : ℕ → ℝ) {d m : ℝ} {N : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hm1 : m ≤ 1)
    (step : ∀ n, m * v n ≤ v (n+1))
    (returns : ∀ n, m*d ≤ v n → v n ≤ d → ∃ k ≤ N, d < v (n+k))
    {start : ℕ} (hstart : d < v start) :
    ∀ n ≥ start, m^N*d ≤ v n := by
  classical
  have loss (a k : ℕ) : m^k * v a ≤ v (a+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        m^(k+1) * v a = m * (m^k * v a) := by ring
        _ ≤ m * v (a+k) := mul_le_mul_of_nonneg_left ih hm.le
        _ ≤ v (a+(k+1)) := by simpa [Nat.add_assoc] using step (a+k)
  intro n hn
  let k := Nat.findGreatest (fun j => d < v j) n
  have hkn : k ≤ n := Nat.findGreatest_le _
  have hk : d < v k := Nat.findGreatest_spec (P := fun j => d < v j) hn hstart
  by_cases heq : k = n
  · exact (mul_le_of_le_one_left hd.le (pow_le_one₀ hm.le hm1)).trans (heq ▸ hk.le)
  have hsucc : k+1 ≤ n := by omega
  have hsmall : v (k+1) ≤ d := le_of_not_gt
    (Nat.findGreatest_is_greatest (by omega : k < k+1) hsucc)
  have hband : m*d ≤ v (k+1) :=
    (mul_le_mul_of_nonneg_left hk.le hm.le).trans (step k)
  obtain ⟨j,hj,hcross⟩ := returns (k+1) hband hsmall
  have hlate : n < k+1+j := by
    by_contra! h
    have := Nat.le_findGreatest (P := fun j => d < v j) h hcross
    change k+1+j ≤ k at this
    omega
  have hlength : n-k ≤ N := by omega
  calc
    m^N*d ≤ m^(n-k)*d :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hm.le hm1 hlength) hd.le
    _ ≤ m^(n-k)*v k := mul_le_mul_of_nonneg_left hk.le (pow_nonneg hm.le _)
    _ ≤ v n := by simpa [Nat.add_sub_of_le hkn] using loss k (n-k)

/-- On a compact set of positive states, continuity turns eventual
crossing of one fixed level into a uniform finite bound on crossing time. -/
theorem bounded_escape_time {X : Type*} [TopologicalSpace X]
    (F : X → X) (V : X → ℝ) (hF : Continuous F) (hV : Continuous V)
    {K : Set X} (hK : IsCompact K) {d : ℝ}
    (escapes : ∀ x ∈ K, ∃ n : ℕ, d < V (F^[n] x)) :
    ∃ N : ℕ, ∀ x ∈ K, ∃ n ≤ N, d < V (F^[n] x) := by
  classical
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover
    (fun n : ℕ => {x | d < V (F^[n] x)})
    (fun n => isOpen_lt continuous_const (hV.comp (hF.iterate n)))
    (by intro x hx; exact mem_iUnion.mpr (escapes x hx))
  refine ⟨s.sup id,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hns,hcross⟩ := mem_iUnion.mp hn
  exact ⟨n,Finset.le_sup (f := id) hns,hcross⟩

/-- A uniform weak persistence level upgrades to a uniform eventual
lower bound for a continuous compact return map with a common positive
one-step loss factor. The crossing time may depend on the initial state. -/
theorem floor_after_crossing {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → X) (V : X → ℝ) (hF : Continuous F) (hV : Continuous V)
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (hm1 : m ≤ 1)
    (step : ∀ x, m * V x ≤ V (F x))
    (weak : ∀ x, 0 < V x → ∃ n : ℕ, d < V (F^[n] x)) :
    ∃ η > (0:ℝ), ∀ x start, d < V (F^[start] x) → ∀ n ≥ start, η ≤ V (F^[n] x) := by
  have hK : IsCompact {x | m*d ≤ V x ∧ V x ≤ d} :=
    ((isClosed_le continuous_const hV).inter (isClosed_le hV continuous_const)).isCompact
  obtain ⟨N,hN⟩ := bounded_escape_time F V hF hV hK
    (fun x hx => weak x ((mul_pos hm hd).trans_le hx.1))
  refine ⟨m^N*d,mul_pos (pow_pos hm _) hd,fun x start hstart => ?_⟩
  refine sequence_lower_bound (fun n => V (F^[n] x)) hd hm hm1
    (fun n => by simpa only [iterate_succ_apply'] using step (F^[n] x)) ?_ hstart
  intro n hlow hhigh
  obtain ⟨k,hk,hcross⟩ := hN (F^[n] x) ⟨hlow,hhigh⟩
  refine ⟨k,hk,?_⟩
  simpa only [Nat.add_comm n k, iterate_add_apply] using hcross

theorem map_persistence_of_weak {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → X) (V : X → ℝ) (hF : Continuous F) (hV : Continuous V)
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (hm1 : m ≤ 1)
    (step : ∀ x, m * V x ≤ V (F x))
    (weak : ∀ x, 0 < V x → ∃ n : ℕ, d < V (F^[n] x)) :
    ∃ η > (0:ℝ), ∀ x, 0 < V x → ∃ start : ℕ,
      ∀ n ≥ start, η ≤ V (F^[n] x) := by
  obtain ⟨η,hη,after⟩ := floor_after_crossing F V hF hV hd hm hm1 step weak
  exact ⟨η,hη,fun x hx => (weak x hx).imp (fun n hn => after x n hn)⟩

/-- The common weak crossing level also gives a compact slab that a single
iterate maps strictly into itself. Every positive orbit enters that slab. -/
theorem trapping_iterate_of_weak {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → X) (V : X → ℝ) (hF : Continuous F) (hV : Continuous V)
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (hm1 : m ≤ 1)
    (step : ∀ x, m * V x ≤ V (F x))
    (weak : ∀ x, 0 < V x → ∃ n : ℕ, d < V (F^[n] x)) :
    ∃ η > (0:ℝ), ∃ N : ℕ, 0 < N ∧
      (∀ x, η ≤ V x → η < V (F^[N] x)) ∧
      ∀ x, 0 < V x → ∃ start : ℕ, ∀ n ≥ start, η ≤ V ((F^[N])^[n] x) := by
  obtain ⟨a,ha,after⟩ := floor_after_crossing F V hF hV hd hm hm1 step weak
  have hη := half_pos ha
  obtain ⟨k,bound⟩ := bounded_escape_time F V hF hV
    (isClosed_le continuous_const hV).isCompact
    (fun x (hx : a/2 ≤ V x) => weak x (hη.trans_le hx))
  refine ⟨a/2,hη,k+1,by omega,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,cross⟩ := bound x hx
    exact (half_lt_self ha).trans_le (after x j cross _ (by omega))
  · intro x hx
    obtain ⟨j,cross⟩ := weak x hx
    refine ⟨j,fun n hn => ?_⟩
    rw [← iterate_mul]
    apply (half_lt_self ha).le.trans (after x j cross _ _)
    exact hn.trans (by nlinarith : n ≤ (k+1)*n)

/-- A common weak escape level for a compact continuous semiflow gives
uniform eventual persistence, provided every segment of length at most
one loses at most a fixed positive factor. -/
theorem flow_persistence_of_weak {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (V : X → ℝ) (hV : Continuous V)
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (hm1 : m ≤ 1)
    (loss : ∀ x, ∀ s ∈ Icc (0:ℝ) 1, m * V x ≤ V (F s x))
    (weak : ∀ x, 0 < V x → ∃ t ≥ (0:ℝ), d < V (F t x)) :
    ∃ η > (0:ℝ), ∀ x, 0 < V x → ∀ᶠ t : ℝ in atTop, η ≤ V (F t x) := by
  have iteration (x : X) (n : ℕ) : (F 1)^[n] x = F (n:ℝ) x := by
    induction n with
    | zero => simpa using (h0 x).symm
    | succ n ih =>
      rw [iterate_succ_apply', ih, hadd 1 zero_le_one _ (by positivity),
        Nat.cast_add, Nat.cast_one]
  have sampled (x : X) (hx : 0 < V x) :
      ∃ n : ℕ, m*d < V ((F 1)^[n] x) := by
    obtain ⟨t,ht,hcross⟩ := weak x hx
    let n := ⌈t⌉₊
    have htN : t ≤ (n:ℝ) := Nat.le_ceil t
    have hNt : (n:ℝ) < t+1 := Nat.ceil_lt_add_one ht
    have hoff : (n:ℝ)-t ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    refine ⟨n,?_⟩
    rw [iteration]
    have h := loss (F t x) _ hoff
    rw [hadd _ hoff.1 t ht, add_sub_cancel] at h
    exact (mul_lt_mul_of_pos_left hcross hm).trans_le h
  obtain ⟨η,hη,hbound⟩ := map_persistence_of_weak (F 1) V
    (hF.comp (continuous_const.prodMk continuous_id)) hV (mul_pos hm hd) hm hm1
    (fun x => loss x 1 ⟨zero_le_one,le_rfl⟩) sampled
  refine ⟨m*η,mul_pos hm hη,fun x hx => ?_⟩
  apply BoundaryRepulsion.continuous_persistence (fun t => V (F t x)) hη hm zero_lt_one
  · obtain ⟨N,hN⟩ := hbound x hx
    exact ⟨N,fun n hn => by simpa [iteration] using hN n hn⟩
  · intro n s hs
    simpa only [mul_one, hadd s hs.1 _ (Nat.cast_nonneg n) x] using loss (F (n:ℝ) x) s hs

end
end Maths.SixSpeciesClassification.CompactPersistence
