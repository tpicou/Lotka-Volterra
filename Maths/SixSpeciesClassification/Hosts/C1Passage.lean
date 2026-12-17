import Maths.SixSpeciesClassification.Hosts.C1Matching
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Local control of the clone ratio at the two clone-absent equilibria.
Subtracting a linear combination of resident log populations removes every
first-order resident term from the drift. -/
namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Matrix Filter Topology Set
noncomputable section

def mask (first : Bool) : Fin 64 := if first then 54 else 53
def resident (first : Bool) : Fin 3 → Fin 6 := ![1, if first then 4 else 2, 5]
def present (first : Bool) (j : Fin 6) := ∃ k, resident first k = j
instance (first : Bool) (j : Fin 6) : Decidable (present first j) := by unfold present; infer_instance

theorem node_data : ∀ b : Bool,
    (∀ k, growthQ (mask b) (resident b k) = 0) ∧
    (∀ j, ¬ present b j → pointQ (mask b) j = 0 ∧ growthQ (mask b) j ≠ 0) ∧
    (∀ k, 0 < pointQ (mask b) (resident b k)) ∧
    (∀ j, baseQ 3 j - baseQ 0 j = (if j = 0 then -baseQ 0 0 else 0) +
      (if j = 3 then baseQ 0 0 else 0)) ∧
    baseQ 0 0 < 0 := by decide +kernel

private def submatrixAt (b : Bool) (H : Interaction) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k l => matrix H s (resident b k) (resident b l)

private theorem regular_near (b : Bool) (H : Interaction) :
    ∀ᶠ s in 𝓝 (0:ℝ), IsUnit (submatrixAt b H s).det := by
  let Q (c : Bool) : Matrix (Fin 3) (Fin 3) ℚ := fun i j => baseQ (resident c i) (resident c j)
  have q (c : Bool) : (Q c).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    cases c <;> decide +kernel
  have nonzero : (submatrixAt b H 0).det ≠ 0 := by
    have d := q b
    rw [Matrix.det_fin_three] at d ⊢
    simp only [submatrixAt,matrix,A,zero_mul,add_zero]
    dsimp only [Q] at d
    exact_mod_cast d
  have c : Continuous (submatrixAt b H) := continuous_matrix fun i j => by unfold submatrixAt matrix; fun_prop
  filter_upwards [(c.matrix_det.continuousAt (x:=0)).eventually_ne nonzero] with s hs
  exact isUnit_iff_ne_zero.mpr hs

def slope (H : Interaction) (j : Fin 6) := direction H 3 j - direction H 0 j

def residual (H : Interaction) (b : Bool) (x : State) :=
  ∑ j, slope H j * (x j - point (mask b) j)

theorem node_rates (H : Interaction) (s : ℝ) (b : Bool) (i : Fin 6) :
    perCapita (matrix H s) (rates H s) (point (mask b)) i = perCapita A r (point (mask b)) i := by
  cases b
  · exact (matched_rates H s i).2
  · exact (matched_rates H s i).1

theorem ratio_rate (H : Interaction) (s : ℝ) (b : Bool) (x : State) :
    perCapita (matrix H s) (rates H s) x 3 - perCapita (matrix H s) (rates H s) x 0 =
      A 0 0 * (x 3 - x 0) + s * residual H b x := by
  let z := point (mask b)
  have dif (i : Fin 6) : perCapita (matrix H s) (rates H s) x i =
      perCapita A r x i + s * ∑ j, direction H i j * (x j - z j) := by
    have h := node_rates H s b i
    change perCapita (matrix H s) (rates H s) z i = _ at h
    simp only [perCapita,matrix,rates,add_mul,mul_assoc,Finset.sum_add_distrib,
      ← Finset.mul_sum,mul_sub,Finset.sum_sub_distrib] at h ⊢
    linarith
  have baseDiff : perCapita A r x 3 - perCapita A r x 0 = A 0 0 * (x 3 - x 0) := by
    have h (j) : A 3 j - A 0 j = (if j = 0 then -A 0 0 else 0) + (if j = 3 then A 0 0 else 0) := by
      unfold A
      have e := congrArg (fun q : ℚ => (q : ℝ)) ((node_data b).2.2.2.1 j)
      by_cases h : j = 0 <;> by_cases h' : j = 3 <;>
        simpa only [h,h',show (0 : Fin 6) ≠ 3 by decide,show (3 : Fin 6) ≠ 0 by decide,
          ite_true,ite_false,Rat.cast_add,Rat.cast_neg,Rat.cast_sub,Rat.cast_zero] using e
    have re : r 3 = r 0 := by rfl
    simp only [perCapita,re,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,← sub_mul,h,
      add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
    simp
    ring
  rw [dif,dif]
  unfold residual slope
  simp only [sub_mul,Finset.sum_sub_distrib, mul_sub]
  dsimp [z] at *
  linarith

def weightsAt (H : Interaction) (b : Bool) (s : ℝ) : Fin 3 → ℝ :=
  (fun k => slope H (resident b k)) ᵥ* (submatrixAt b H s)⁻¹

def coefficientsAt (H : Interaction) (b : Bool) (s : ℝ) (j : Fin 6) :=
  slope H j - ∑ k, weightsAt H b s k * matrix H s (resident b k) j

theorem weights_continuous (H : Interaction) (b : Bool) :
    ContinuousAt (weightsAt H b) 0 := by
  have reg := (regular_near b H).self_of_nhds
  have mc : Continuous (submatrixAt b H) := continuous_matrix fun i j => by unfold submatrixAt matrix; fun_prop
  have invc : ContinuousAt (fun s => (submatrixAt b H s)⁻¹) 0 := by
    apply (continuousAt_matrix_inv _ _).comp mc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp reg)
  apply continuousAt_pi.mpr
  intro j
  change Tendsto (fun s => ∑ i, slope H (resident b i) * (submatrixAt b H s)⁻¹ i j) (𝓝 0)
    (𝓝 (∑ i, slope H (resident b i) * (submatrixAt b H 0)⁻¹ i j))
  apply tendsto_finsetSum
  intro i _
  have v : ContinuousAt (fun s => (submatrixAt b H s)⁻¹ i j) 0 :=
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp invc)
  exact v.const_mul _

theorem coefficients_continuous (H : Interaction) (b : Bool) (j : Fin 6) :
    ContinuousAt (fun s => coefficientsAt H b s j) 0 := by
  apply ContinuousAt.sub continuousAt_const
  apply tendsto_finsetSum
  intro i _
  have a : Continuous (fun s => matrix H s (resident b i) j) := by unfold matrix; fun_prop
  exact ((continuous_apply i).continuousAt.comp (weights_continuous H b)).mul a.continuousAt

/-- The forcing in the ratio equation is an exact linear combination of
resident growth rates and absent population sizes. -/
theorem resident_decomposition (H : Interaction) (b : Bool) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      (∀ k, coefficientsAt H b s (resident b k) = 0) ∧ ∀ x : State, residual H b x =
        (∑ k, weightsAt H b s k * perCapita (matrix H s) (rates H s) x (resident b k)) +
        ∑ j, coefficientsAt H b s j * x j := by
  filter_upwards [regular_near b H] with s reg
  let B := matrix H s
  let M := submatrixAt b H s
  let u := fun k => slope H (resident b k)
  let weights := u ᵥ* M⁻¹
  let β := fun j => slope H j - ∑ k, weights k * B (resident b k) j
  have solve : weights ᵥ* M = u := by
    dsimp [weights]
    rw [vecMul_vecMul,nonsing_inv_mul _ reg,vecMul_one]
  have zero (k) : β (resident b k) = 0 := by
    apply sub_eq_zero.mpr
    exact (congrFun solve k).symm
  refine ⟨zero,fun x => ?_⟩
  let z := point (mask b)
  have gr (k) : perCapita B (rates H s) x (resident b k) =
      ∑ j, B (resident b k) j * (x j - z j) := by
    have n := node_rates H s b (resident b k)
    rw [growth_point,(node_data b).1 k,Rat.cast_zero] at n
    change perCapita B (rates H s) z (resident b k) = 0 at n
    simp only [perCapita,mul_sub,Finset.sum_sub_distrib] at n ⊢
    linarith
  have beta_node (j : Fin 6) : β j * z j = 0 := by
    by_cases h : present b j
    · obtain ⟨k,rfl⟩ := h
      simp [zero]
    · have a := ((node_data b).2.1 j h).1
      simp [z,point,a]
  change _ = (∑ k, weights k * perCapita B (rates H s) x (resident b k)) + ∑ j, β j * x j
  simp_rw [gr,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  have n := beta_node j
  dsimp only [β] at n ⊢
  dsimp only [z] at n ⊢
  linarith only [n,show (∑ k, weights k * B (resident b k) j) * (x j - point (mask b) j) +
      (slope H j - ∑ k, weights k * B (resident b k) j) * x j =
      slope H j * (x j - point (mask b) j) +
      (slope H j - ∑ k, weights k * B (resident b k) j) * point (mask b) j by ring]

end
end C1Hosts
