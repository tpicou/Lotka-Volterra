import Maths.LotkaVolterraRelayReduction.LiftCycle

/-! Rational certificates for the margin of a specified set of persistence weights. -/
namespace Maths.LotkaVolterraRelayReduction.WeightMargin
open CertifiedFace NonnegativeLift
variable {n : ℕ} (F : Input (Fin n)) (w : Fin n → ℚ)

def growthQ (x : Fin n → ℚ) (i : Fin n) := F.r i + ∑ j, F.A i j * x j

/-- A dual combination of resident rows either bounds weighted invasion or excludes a support. -/
structure Row (n : ℕ) where
  reject : Bool
  dual : Fin n → ℚ

def coeff (b : Row n) (i : Fin n) : ℚ := (if b.reject then 0 else w i) - b.dual i

def Row.Valid (T : Finset (Fin n)) (b : Row n) : Prop :=
  (∀ i, i ∉ T → b.dual i = 0) ∧ (∀ j ∈ T, 0 ≤ F.slope (coeff w b) j) ∧
  if b.reject then 0 ≤ F.intercept (coeff w b) ∧
    (0 < F.intercept (coeff w b) ∨ ∃ i ∈ T, 0 < F.slope (coeff w b) i)
  else 1 ≤ F.intercept (coeff w b)

instance (T : Finset (Fin n)) (b : Row n) : Decidable (b.Valid F w T) := by
  unfold Row.Valid; infer_instance

def Lower : Prop := ∀ T, ¬ F.target ⊆ T → ∀ x, OnSupport F T x →
  1 ≤ ∑ i, (w i : ℝ) * F.rate x i

def Attained : Prop := ∃ T, ¬ F.target ⊆ T ∧ ∃ x, OnSupport F T x ∧
  ∑ i, (w i : ℝ) * F.rate x i = 1

theorem lower_of_rows (rows : Finset (Fin n) → Row n)
    (valid : ∀ T, ¬ F.target ⊆ T → (rows T).Valid F w T) : Lower F w := by
  intro T missing x hx
  let b := rows T
  have ok : b.Valid F w T := valid T missing
  have nn (j) : 0 ≤ (F.slope (coeff w b) j : ℝ) * x j := by
    by_cases h : j ∈ T
    · exact mul_nonneg (by exact_mod_cast ok.2.1 j h) (hx.1 j h).1.le
    · simp [hx.2 j h]
  have ident (i) : (coeff w b i : ℝ) * F.rate x i =
      if b.reject then 0 else (w i : ℝ) * F.rate x i := by
    by_cases hi : i ∈ T
    · simp [(hx.1 i hi).2]
    · cases flag : b.reject <;> simp [coeff, flag, ok.1 i hi]
  have eqn := F.weighted (coeff w b) x
  simp_rw [ident] at eqn
  cases flag : b.reject with
  | false =>
    have bound : 1 ≤ F.intercept (coeff w b) := by simpa [flag] using ok.2.2
    simp only [flag, Bool.false_eq_true, ite_false] at eqn
    rw [eqn]
    exact le_add_of_le_of_nonneg (by exact_mod_cast bound) (Finset.sum_nonneg fun i _ => nn i)
  | true =>
    obtain ⟨base, strict⟩ : 0 ≤ F.intercept (coeff w b) ∧
        (0 < F.intercept (coeff w b) ∨ ∃ i ∈ T, 0 < F.slope (coeff w b) i) := by
      simpa [flag] using ok.2.2
    have pos : 0 < (F.intercept (coeff w b) : ℝ) + ∑ j, (F.slope (coeff w b) j : ℝ) * x j := by
      rcases strict with h | ⟨j,hj,h⟩
      · exact add_pos_of_pos_of_nonneg (by exact_mod_cast h) (Finset.sum_nonneg fun i _ => nn i)
      · exact add_pos_of_nonneg_of_pos (by exact_mod_cast base) (Finset.sum_pos'
          (fun i _ => nn i) ⟨j, Finset.mem_univ _, mul_pos (by exact_mod_cast h) (hx.1 j hj).1⟩)
    simp [flag] at eqn
    linarith

def Witness (x : Fin n → ℚ) : Prop :=
  (∃ i ∈ F.target, x i = 0) ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 < x i → growthQ F x i = 0) ∧
  (∑ i, w i * growthQ F x i) = 1

instance (x : Fin n → ℚ) : Decidable (Witness F w x) := by unfold Witness; infer_instance

theorem attained_of_witness (x : Fin n → ℚ) (ok : Witness F w x) : Attained F w := by
  let T := Finset.univ.filter fun i => 0 < x i
  have mem (i) : i ∈ T ↔ 0 < x i := by simp [T]
  have growth (i) : F.rate (fun j => (x j : ℝ)) i = (growthQ F x i : ℝ) := by
    simp [Input.rate, Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth, growthQ]
  obtain ⟨i,hi,zero⟩ := ok.1
  refine ⟨T, fun h => (mem i).mp (h hi) |>.ne' zero, fun j => (x j : ℝ), ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    exact ⟨Rat.cast_pos.mpr ((mem j).mp hj), by rw [growth, ok.2.2.1 j ((mem j).mp hj), Rat.cast_zero]⟩
  · intro j hj
    have z := le_antisymm (le_of_not_gt (fun pos => hj ((mem j).mpr pos))) (ok.2.1 j)
    simp [z]
  · simp_rw [growth]
    exact_mod_cast ok.2.2.2

theorem face_weights (zero : w F.loser = 0) (lo : Lower F w) :
    SelectivePersistence.FaceWeights (fun i j => (F.A i j : ℝ)) (fun i => (F.r i : ℝ))
      F.target (fun i => (w i : ℝ)) := by
  intro T miss x on off
  have bound := lo T miss x ⟨on, off⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F.loser), zero] at bound
  change 0 < ∑ i : F.target, (w i : ℝ) * F.rate x i
  rw [Finset.sum_coe_sort F.target (fun i => (w i : ℝ) * F.rate x i)]
  simp only [Rat.cast_zero, zero_mul, zero_add] at bound
  exact lt_of_lt_of_le zero_lt_one bound

open CertifiedCycle

def restricted {N K : ℕ} (S : Packet N (n+1) K) (slot : Fin K → Fin (n+1))
    (a : Fin K) (i : Fin n) := (S.face a).data.weight ((slot a).succAbove i)

theorem conditions (aux : F.Auxiliary) (zero : w F.loser = 0) (pos : ∀ i ∈ F.target, 0 < w i)
    (bound : Lower F w) : F.Conditions :=
  ⟨aux.1, aux.2.1, aux.2.2.1, aux.2.2.2.1, aux.2.2.2.2,
    (fun i => (w i : ℝ)), fun i => Rat.cast_pos.mpr (pos i i.property), face_weights F w zero bound⟩

end Maths.LotkaVolterraRelayReduction.WeightMargin
