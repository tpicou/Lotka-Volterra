import Maths.SixSpeciesClassification.TerminalWitness
import Maths.SixSpeciesClassification.CatalogueWitnesses
import Maths.SixSpeciesClassification.ContractingWindows

namespace Maths.SixSpeciesClassification.B1Realization
open Set Maths.Counterexample Terminal
noncomputable section

def A : Interaction := fun i j => b1.interaction i j
def r : State := fun i => b1.intrinsic i
def w : Fin 6 → ℕ := ![7,10,9,29,27,32]
def node : Fin 6 → Fin 64 := ![15,29,39,54,57,58]
def faceQ (s : Fin 64) (i : Fin 6) : ℚ :=
  (density b1 s i : ℚ) / (b1.denominator[s.val]! : ℚ)
def face (s : Fin 64) : State := fun i => (faceQ s i : ℝ)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem checks :
    (∀ i, 0 < faceQ 63 i ∧ (b1.intrinsic i : ℚ) + ∑ j, (b1.interaction i j : ℚ) * faceQ 63 j = 0) ∧
    (∀ s : Fin 64, ∀ i : Fin 6, (b1.intrinsic i : ℚ) + ∑ j, (b1.interaction i j : ℚ) * faceQ s j =
      (rate b1 s i : ℚ)/(b1.denominator[s.val]! : ℚ)) ∧
    (∀ k : Fin 6, (node k).val ∈ b1.component ∧
      (∑ i, (w i : ℚ) * ((b1.intrinsic i : ℚ) + ∑ j, (b1.interaction i j : ℚ) * faceQ (node k) j))
        ≤ -(139/271:ℚ)) ∧
    (∀ s ∈ catalogue, s.name = "B1".toList → s.rows.length = 6 ∧ ∀ i j : Fin 6,
      (b1.interaction i j < 0 ↔ s.integerEntry i j < 0) ∧
      (0 < b1.interaction i j ↔ 0 < s.integerEntry i j)) := by decide +kernel

theorem positive_equilibrium : (∀ i, 0 < face 63 i) ∧ ∀ i, perCapita A r (face 63) i = 0 := by
  constructor <;> intro i
  · unfold face; exact_mod_cast (checks.1 i).1
  · unfold perCapita A r face; exact_mod_cast (checks.1 i).2

theorem face_rates (s : Fin 64) (i : Fin 6) :
    perCapita A r (face s) i = (rate b1 s i : ℝ)/(b1.denominator[s.val]! : ℝ) := by
  unfold perCapita A r face
  exact_mod_cast checks.2.1 s i

def meanGrowth (k : Fin 6) : ℝ := ∑ i, (w i : ℝ) * perCapita A r (face (node k)) i

theorem terminal_margin (k : Fin 6) : meanGrowth k ≤ -(139/271:ℝ) := by
  unfold meanGrowth perCapita A r face
  have h := (Rat.cast_le (K := ℝ)).mpr (checks.2.2.1 k).2
  push_cast at h
  exact h

theorem mixture_margin (p : Fin 6 → ℝ) (nonnegative : ∀ k, 0 ≤ p k) (mass : ∑ k, p k = 1) :
    (∑ k, p k * meanGrowth k) ≤ -(139/271:ℝ) := by
  calc _ ≤ ∑ k, p k * (-(139/271:ℝ)) :=
           Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (terminal_margin k) (nonnegative k))
       _ = _ := by rw [← Finset.sum_mul,mass,one_mul]

/-- A return to N with average weighted growth within the indicated one-sided
error of a mixture of B1's six terminal supports suffices. Constructing this
return region from the boundary dynamics is an explicit remaining premise. -/
theorem named_failure_of_terminal_windows {s : Seed} (hs : s ∈ catalogue) (name : s.name = "B1".toList)
    (N : Set State) (start : ∃ z ∈ N, ∀ i, 0 < z i) {T : ℝ} (hT : 0 < T)
    (returns : ∀ x, Maths.LotkaVolterra.Solution A r x → x 0 ∈ N → (∀ i, 0 < x 0 i) →
      x T ∈ N ∧ ∃ p : Fin 6 → ℝ, (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
        ContractingWindows.window A r w x T / T ≤ (∑ k, p k * meanGrowth k) + 139/542) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun i j : Fin 6 => (s.integerEntry i j : ℝ)) := by
  intro h
  have fails := ContractingWindows.not_permanent w N start hT
    (c := -(139/542:ℝ)*T) (mul_neg_of_neg_of_pos (by norm_num) hT) (A := A) (r := r) (by
      intro x sol hx hp
      obtain ⟨ret,p,np,mass,approx⟩ := returns x sol hx hp
      refine ⟨ret,(div_le_iff₀ hT).mp ?_⟩
      linarith [mixture_margin p np mass])
  apply fails (h A _ r ⟨face 63,positive_equilibrium⟩)
  intro i j
  change ((b1.interaction i j : ℝ) < 0 ↔ (s.integerEntry i j : ℝ) < 0) ∧
    (0 < (b1.interaction i j : ℝ) ↔ 0 < (s.integerEntry i j : ℝ))
  exact_mod_cast (checks.2.2.2 s hs name).2 i j

end
end Maths.SixSpeciesClassification.B1Realization
