import Maths.Counterexample.Certificate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Estimates used when shifting a small-invader solution to its exit time.
The comparison lemmas hold for every local trajectory satisfying the stated
differential inequalities on the whole closed interval. -/

namespace Maths.Counterexample

open Set Filter Topology

private theorem antitoneOn_Icc_of_rate {a b : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (d s) s)
    (hn : ∀ s ∈ Icc a b, d s ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hn t (interior_subset ht))

/-- The energy of the residents remains at most a constant times the square
of the invader's density during exit, starting with zero resident deviation.
It suffices here to control the forcing by Ku², since negative dissipation can
be discarded in this upper estimate. -/
theorem resident_energy_during_exit {a b K rateMin : ℝ} {u W du dW : ℝ → ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hMin : 0 < rateMin)
    (hu : ∀ s ∈ Icc a b, HasDerivAt u (du s) s)
    (hw : ∀ s ∈ Icc a b, HasDerivAt W (dW s) s)
    (hp : ∀ s ∈ Icc a b, 0 ≤ u s)
    (hg : ∀ s ∈ Icc a b, rateMin*u s ≤ du s)
    (hf : ∀ s ∈ Icc a b, dW s ≤ K*(u s)^2)
    (h0 : W a = 0) :
    ∀ t ∈ Icc a b, W t ≤ K/(2*rateMin)*(u t)^2 := by
  let A := K/(2*rateMin)
  have ha : 0 ≤ A := div_nonneg hK (by positivity)
  have hid : A*(2*rateMin) = K := by dsimp [A]; field_simp
  have hmono : AntitoneOn (fun s => W s - A * (u s)^2) (Icc a b) := by
    apply antitoneOn_Icc_of_rate
      (d := fun s => dW s - A*(2*u s*du s))
    · intro s hs
      convert (hw s hs).sub (((hu s hs).pow 2).const_mul A) using 1
      ring
    · intro s hs
      have hmul := mul_le_mul_of_nonneg_left (hg s hs)
        (show 0 ≤ A*(2*u s) by exact mul_nonneg ha (mul_nonneg (by norm_num) (hp s hs)))
      calc
        dW s - A*(2*u s*du s) ≤ K*(u s)^2 - A*(2*u s*(rateMin*u s)) := by linarith [hf s hs]
        _ = (K-A*(2*rateMin))*(u s)^2 := by ring
        _ = 0 := by rw [hid]; ring
  intro t ht
  have h := hmono (show a ∈ Icc a b from ⟨le_rfl, hab⟩) ht ht.1
  dsimp at h
  rw [h0] at h
  linarith [mul_nonneg ha (sq_nonneg (u a))]

/-- If an invader grows at least at rate λ up to an exit, its earlier density
is exponentially small relative to its exit density, uniformly in the starting
density. This is the bound needed when exit times tend to infinity. -/
theorem invader_before_exit {a b rateMin : ℝ} {u du : ℝ → ℝ}
    (hu : ∀ s ∈ Icc a b, HasDerivAt u (du s) s)
    (hp : ∀ s ∈ Icc a b, 0 < u s)
    (hg : ∀ s ∈ Icc a b, rateMin*u s ≤ du s) {t : ℝ} (ht : t ∈ Icc a b) :
    u t ≤ u b * Real.exp (-rateMin*(b-t)) := by
  have mono : AntitoneOn (fun s => rateMin*s-Real.log (u s)) (Icc a b) := by
    apply antitoneOn_Icc_of_rate
      (d := fun s => rateMin*1-du s/u s)
    · intro s hs
      exact ((hasDerivAt_id s).const_mul rateMin).sub ((hu s hs).log (hp s hs).ne')
    · intro s hs
      have h := (le_div_iff₀ (hp s hs)).2 (hg s hs)
      linarith
  have hb : b ∈ Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  have h := mono ht hb ht.2
  dsimp at h
  have he : Real.log (u t) ≤ Real.log (u b) + (-rateMin*(b-t)) := by linarith
  simpa [Real.exp_add, Real.exp_log (hp t ht), Real.exp_log (hp b hb)] using Real.exp_le_exp.mpr he

/-- The time needed to reach a fixed positive exit density from a small
positive seed is at least the log ratio divided by the maximal growth rate. -/
theorem exit_time_lower_bound {a b Λ : ℝ} {u du : ℝ → ℝ} (hab : a ≤ b) (hΛ : 0 < Λ)
    (hu : ∀ s ∈ Icc a b, HasDerivAt u (du s) s)
    (hp : ∀ s ∈ Icc a b, 0 < u s)
    (hg : ∀ s ∈ Icc a b, du s ≤ Λ*u s) :
    Real.log (u b / u a) / Λ ≤ b - a := by
  have mono : AntitoneOn (fun s => Real.log (u s)-Λ*s) (Icc a b) := by
    apply antitoneOn_Icc_of_rate (d := fun s => du s/u s-Λ*1)
    · intro s hs
      exact ((hu s hs).log (hp s hs).ne').sub ((hasDerivAt_id s).const_mul Λ)
    · intro s hs
      have h := (div_le_iff₀ (hp s hs)).2 (hg s hs)
      linarith
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have h := mono ha hb hab
  dsimp at h
  rw [Real.log_div (hp b hb).ne' (hp a ha).ne', div_le_iff₀ hΛ]
  linarith

noncomputable section

def sourceWeights : Fin 4 → State := ![weights1346, weights1346, weights12346, weights12356]

/-- A point in the source-and-invader face, with resident deviations y and invader u. -/
def exitState (k : Fin 4) (y : State) (u : ℝ) : State :=
  fun i => cycleNode k i + y i + if i = invader k then u else 0

/-- The derivative of the weighted resident relative entropy at the exit state. -/
def residentDrift (k : Fin 4) (y : State) (u : ℝ) :=
  ∑ i, sourceWeights k i * y i * growth (exitState k y u) i

/-- At each of the four source equilibria, the forcing of resident entropy
is at most a fixed multiple of the squared invader abundance. -/
theorem residentDrift_le_square (k : Fin 4) (y : State) (u : ℝ)
    (hy : ∀ i, cycleNode k i = 0 → y i = 0) :
    residentDrift k y u ≤ 400000000 * u^2 := by
  fin_cases k
  · have h1 := hy 1 (by norm_num [cycleNode])
    have h3 := hy 3 (by norm_num [cycleNode])
    have h4 := hy 4 (by norm_num [cycleNode])
    have hd := vl_1346 y h1 h4
    norm_num [residentDrift, exitState, sourceWeights, cycleNode, growth, invader,
      Fin.sum_univ_succ, weights1346, dissipation, witnessA, h1, h3, h4] at hd ⊢
    nlinarith only [hd, sq_nonneg u, sq_nonneg (y 0), sq_nonneg (y 2), sq_nonneg (y 5)]
  · have h1 := hy 1 (by norm_num [cycleNode])
    have h4 := hy 4 (by norm_num [cycleNode])
    have hd := vl_1346 y h1 h4
    norm_num [residentDrift, exitState, sourceWeights, cycleNode, growth, invader,
      Fin.sum_univ_succ, weights1346, dissipation, witnessA, h1, h4] at hd ⊢
    nlinarith only [hd, sq_nonneg u, sq_nonneg (y 0-1000*u), sq_nonneg (y 5-12000*u),
      sq_nonneg (y 2), sq_nonneg (y 3)]
  · have h2 := hy 2 (by norm_num [cycleNode])
    have h4 := hy 4 (by norm_num [cycleNode])
    have hd := vl_12346 y h4
    norm_num [residentDrift, exitState, sourceWeights, cycleNode, growth, invader,
      Fin.sum_univ_succ, weights12346, dissipation, witnessA, h2, h4] at hd ⊢
    nlinarith only [hd, sq_nonneg u, sq_nonneg (y 3+864000*u), sq_nonneg (y 0),
      sq_nonneg (y 1), sq_nonneg (y 5)]
  · have h2 := hy 2 (by norm_num [cycleNode])
    have h3 := hy 3 (by norm_num [cycleNode])
    have hd := vl_12356 y h3
    norm_num [residentDrift, exitState, sourceWeights, cycleNode, growth, invader,
      Fin.sum_univ_succ, weights12356, dissipation, witnessA, h2, h3] at hd ⊢
    nlinarith only [hd, sq_nonneg u, sq_nonneg (y 0-2000*u), sq_nonneg (y 1),
      sq_nonneg (y 4), sq_nonneg (y 5)]

/-- On a neighborhood of each node, the invader's per-capita rate is bounded
between one half and twice its strictly positive rate at the node. -/
theorem invader_rate_near_source (k : Fin 4) :
    ∀ᶠ z in 𝓝 (cycleNode k),
      growth (cycleNode k) (invader k)/2 < growth z (invader k) ∧
        growth z (invader k) < 2*growth (cycleNode k) (invader k) := by
  have hc (i : Fin 6) : Continuous (fun z : State => growth z i) := by
    fin_cases i <;> simp [growth] <;> fun_prop
  have h := ((cycle_invasion_sign k (invader k)).1).2 rfl
  apply Filter.Eventually.and
  · exact ((hc (invader k)).continuousAt (x := cycleNode k)).eventually
      (eventually_gt_nhds (by linarith : growth (cycleNode k) (invader k)/2 <
        growth (cycleNode k) (invader k)))
  · exact ((hc (invader k)).continuousAt (x := cycleNode k)).eventually
      (eventually_lt_nhds (by linarith : growth (cycleNode k) (invader k) <
        2*growth (cycleNode k) (invader k)))

end
end Maths.Counterexample
