import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! A chain of positive bounded ratios cannot close through a ratio tending to zero. -/
namespace Maths.SixSpeciesClassification.LimitingRelays

open Filter Topology

theorem path_bound {m : ℕ} {u : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ k < m, u (k+1) ≤ C * u k) : u m ≤ C^m * u 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    calc
      u (n+1) ≤ C * u n := hs n (Nat.lt_succ_self _)
      _ ≤ C * (C^n * u 0) :=
        mul_le_mul_of_nonneg_left (ih (fun k hk => hs k (Nat.lt_trans hk (Nat.lt_succ_self _)))) hC
      _ = C^(n+1) * u 0 := by rw [pow_succ, mul_comm (C^n) C, mul_assoc]

theorem no_closing_ratio {m : ℕ} {u : ℕ → ℝ} {C e : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e) (hu : 0 < u 0)
    (hs : ∀ k < m, u (k+1) ≤ C * u k) (hclose : u 0 ≤ e * u m) :
    1 ≤ e * C^m := by
  have h := hclose.trans (mul_le_mul_of_nonneg_left (path_bound hC hs) he)
  rw [← mul_assoc] at h
  by_contra! hn
  exact (not_lt_of_ge h) (by simpa using (mul_lt_mul_of_pos_right hn hu))

theorem no_vanishing_cycle {m : ℕ} {u : ℕ → ℕ → ℝ} {C : ℝ} {e : ℕ → ℝ}
    (hC : 0 ≤ C) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 0 ≤ e n ∧ 0 < u n 0 ∧
      (∀ k < m, u n (k+1) ≤ C * u n k) ∧ u n 0 ≤ e n * u n m) : False := by
  have tends : Tendsto (fun n => e n * C^m) atTop (𝓝 0) := by
    simpa using he.mul_const (C^m)
  have small := (tendsto_order.mp tends).2 1 zero_lt_one
  obtain ⟨n, hn, hlt⟩ := (h.and small).exists
  exact (not_lt_of_ge (no_closing_ratio hC hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)) hlt

end Maths.SixSpeciesClassification.LimitingRelays
