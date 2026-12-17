import Maths.Counterexample.Exit
import Maths.Counterexample.Connections

/-! Uniform control of resident displacement by the growing invader near a saddle. -/
namespace Maths.Counterexample
open Set Filter Topology
noncomputable section

/-- Relative entropy controls squared distance on the bounded interval occupied by
resident populations near a node. -/
theorem coordinateEntropy_controls_square {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (ha' : a ≤ 41) (hu' : u ≤ 41) : (u-a)^2 ≤ 196 * coordinateEntropy a u := by
  have h := mul_nonneg (by positivity : 0 ≤ 2*Real.sqrt a)
    (coordinateEntropy_nonneg (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hu))
  unfold coordinateEntropy at h
  rw [Real.log_sqrt hu.le, Real.log_sqrt ha.le] at h
  have h1 : (Real.sqrt u - Real.sqrt a)^2 ≤ coordinateEntropy a u := by
    unfold coordinateEntropy
    calc
      _ ≤ u-a-(Real.sqrt a)^2*(Real.log u-Real.log a) := by
        nlinarith only [h, Real.sq_sqrt hu.le, Real.sq_sqrt ha.le]
      _ = _ := by rw [Real.sq_sqrt ha.le]
  have ha7 : Real.sqrt a ≤ 7 := by nlinarith [Real.sq_sqrt ha.le]
  have hu7 : Real.sqrt u ≤ 7 := by nlinarith [Real.sq_sqrt hu.le]
  have hsum : (Real.sqrt u + Real.sqrt a)^2 ≤ 196 := by
    nlinarith [sq_nonneg (Real.sqrt u + Real.sqrt a), Real.sqrt_nonneg u,
      Real.sqrt_nonneg a, mul_nonneg (by linarith : 0 ≤ 14-(Real.sqrt u+Real.sqrt a))
        (by positivity : 0 ≤ 14+(Real.sqrt u+Real.sqrt a))]
  have heq : u-a = (Real.sqrt u - Real.sqrt a)*(Real.sqrt u + Real.sqrt a) := by
    nlinarith only [Real.sq_sqrt hu.le, Real.sq_sqrt ha.le]
  calc
    (u-a)^2 = (Real.sqrt u - Real.sqrt a)^2 * (Real.sqrt u + Real.sqrt a)^2 := by rw [heq, mul_pow]
    _ ≤ (Real.sqrt u - Real.sqrt a)^2 * 196 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ 196 * coordinateEntropy a u := by linarith

private theorem node_bounds (k : Fin 4) (i : Fin 6) :
    0 ≤ cycleNode k i ∧ cycleNode k i ≤ 40 ∧
    (0 < cycleNode k i → (1:ℝ)/144 ≤ sourceWeights k i) := by
  fin_cases k <;> fin_cases i <;> norm_num [cycleNode, sourceWeights,
    weights1346, weights12346, weights12356, Matrix.cons_val_succ]

theorem seed_distance_control (k : Fin 4) {x : ℝ → State} (hx : ForwardSolution x)
    {ε T : ℝ} (hε : 0 < ε) (h0 : x 0 = exitState k 0 ε)
    (hnear : ∀ s ∈ Icc 0 T, dist (x s) (cycleNode k) ≤ 1)
    (hrate : ∀ s ∈ Icc 0 T, (1:ℝ)/2 ≤ growth (x s) (invader k)) :
    ∀ t ∈ Icc 0 T, dist (x t) (cycleNode k) ≤ 4000000 * x t (invader k) := by
  classical
  let z := cycleNode k
  let j := invader k
  let u := fun s => x s j
  let R := fun s i => if z i = 0 then 0 else x s i-z i
  let H := fun s i => if z i = 0 then 0 else sourceWeights k i * coordinateEntropy (z i) (x s i)
  let W := fun s => ∑ i, H s i
  have zj : z j = 0 := by fin_cases k <;> norm_num [z,j,cycleNode,invader]
  have initial (i : Fin 6) : x 0 i = z i + (if i = j then ε else 0) := by
    simp [h0,exitState,z,j]
  have rpos (s : ℝ) (hs : 0 ≤ s) (i : Fin 6) (hi : z i ≠ 0) : 0 < x s i := by
    have hij : i ≠ j := fun h => hi (h ▸ zj)
    apply (forward_support hx i hs).2.mpr
    simpa [initial,hij] using lt_of_le_of_ne (node_bounds k i).1 (Ne.symm hi)
  have upos (s : ℝ) (hs : 0 ≤ s) : 0 < u s := by
    apply (forward_support hx j hs).2.mpr
    simpa [initial,zj] using hε
  have zero (s : ℝ) (hs : 0 ≤ s) (i : Fin 6) (hi : z i = 0) (hij : i ≠ j) : x s i = 0 := by
    apply (forward_support hx i hs).1.mpr
    simp [initial,hi,hij]
  have decomp (s : ℝ) (hs : 0 ≤ s) : exitState k (R s) (u s) = x s := by
    funext i
    change z i + R s i + (if i = j then u s else 0) = x s i
    by_cases hij : i = j
    · subst i; simp [R,zj,u]
    · by_cases hi : z i = 0
      · simp [R,hi,hij,zero s hs i hi hij]
      · simp [R,hi,hij]
  have dW (s : ℝ) (hs : 0 ≤ s) : HasDerivAt W (residentDrift k (R s) (u s)) s := by
    unfold residentDrift
    rw [decomp s hs]
    apply HasDerivAt.fun_sum
    intro i _
    by_cases hi : z i = 0
    · simpa [H,R,hi] using (hasDerivAt_const s (0:ℝ))
    · simpa [H,R,hi,mul_assoc] using
        (coordinateEntropy_derivative (a := z i) (hx s hs i) (rpos s hs i hi)).const_mul (sourceWeights k i)
  have W0 : W 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : z i = 0
    · simp [H,hi]
    · have hij : i ≠ j := fun h => hi (h ▸ zj)
      simp [H,hi,initial,hij,coordinateEntropy]
  intro t ht
  have henergy := resident_energy_during_exit (a := 0) (b := T) (K := 400000000)
    (rateMin := (1:ℝ)/2) (u := u) (W := W) (ht.1.trans ht.2) (by norm_num) (by norm_num)
    (fun s hs => hx s hs.1 j) (fun s hs => dW s hs.1)
    (fun s hs => (upos s hs.1).le)
    (fun s hs => by
      change (1:ℝ)/2 * u s ≤ u s * growth (x s) j
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hrate s hs) (upos s hs.1).le)
    (fun s _ => residentDrift_le_square k _ _ (fun i hi => by simp [R,z,hi])) W0 t ht
  norm_num at henergy
  have hpos := upos t ht.1
  apply (dist_pi_le_iff (by positivity : 0 ≤ 4000000 * u t)).mpr
  intro i
  rw [Real.dist_eq]
  change |x t i-z i| ≤ 4000000*u t
  by_cases hij : i = j
  · subst i; rw [zj,sub_zero,abs_of_pos hpos]; linarith
  by_cases hi : z i = 0
  · rw [zero t ht.1 i hi hij, hi, sub_self, abs_zero]; positivity
  have hzi : 0 < z i := lt_of_le_of_ne (node_bounds k i).1 (Ne.symm hi)
  have hH (l : Fin 6) : 0 ≤ H t l := by
    by_cases hl : z l = 0
    · simp [H,hl]
    · have hh := (node_bounds k l).2.2 (lt_of_le_of_ne (node_bounds k l).1 (Ne.symm hl))
      simp only [H,ite_eq_right hl]
      exact mul_nonneg (by linarith) (coordinateEntropy_nonneg
        (lt_of_le_of_ne (node_bounds k l).1 (Ne.symm hl)) (rpos t ht.1 l hl))
  have hle : H t i ≤ W t := Finset.single_le_sum (fun l _ => hH l) (Finset.mem_univ i)
  simp only [H,ite_eq_right hi] at hle
  have hC := mul_le_mul_of_nonneg_right ((node_bounds k i).2.2 hzi)
    (coordinateEntropy_nonneg hzi (rpos t ht.1 i hi))
  have hd := (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)).1 (hnear t ht) i
  rw [Real.dist_eq] at hd
  have hz40 := (node_bounds k i).2.1
  have hquad := coordinateEntropy_controls_square hzi (rpos t ht.1 i hi)
    (by linarith) (by linarith [(abs_le.mp hd).2])
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith only [hquad,hle,hC,henergy,sq_nonneg (u t)]

end
end Maths.Counterexample
