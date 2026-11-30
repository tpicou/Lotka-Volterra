import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! A rank-one relay in any finite-dimensional Lotka–Volterra system.
Old species have indices `some i`; the relay has index `none`. -/

namespace Maths.SixSpeciesClassification.Relay
noncomputable section
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def growth (B : ι → ι → ℝ) (r x : ι → ℝ) (i : ι) : ℝ :=
  r i + ∑ j, B i j * x j

def Equilibrium (B : ι → ι → ℝ) (r x : ι → ℝ) : Prop :=
  ∀ i, x i * growth B r x i = 0

def height (K : ℝ) (v x : ι → ℝ) : ℝ := K + ∑ i, v i * x i

def lift (K : ℝ) (v x : ι → ℝ) : Option ι → ℝ
  | none => height K v x
  | some i => x i

/-- With speed equal to the reciprocal of the fast time scale, the relay's
per-capita equation is speed times its distance below the graph. -/
def interaction (B : ι → ι → ℝ) (u v : ι → ℝ) (speed : ℝ) : Option ι → Option ι → ℝ
  | some i, some j => B i j - u i * v j
  | some i, none => u i
  | none, some j => speed * v j
  | none, none => -speed

def intrinsic (r u : ι → ℝ) (K speed : ℝ) : Option ι → ℝ
  | some i => r i - K * u i
  | none => speed * K

variable (B : ι → ι → ℝ) (r u v : ι → ℝ) (K speed : ℝ)

/-- Off the graph, the change in an old invasion rate is exactly the output
coupling times the relay's displacement. This also holds at absent species. -/
theorem old_growth (w : Option ι → ℝ) (i : ι) :
    growth (interaction B u v speed) (intrinsic r u K speed) w (some i) =
      growth B r (fun j => w (some j)) i +
        u i * (w none - height K v (fun j => w (some j))) := by
  classical
  simp only [growth, Fintype.sum_option, interaction, intrinsic, height, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem relay_growth (w : Option ι → ℝ) :
    growth (interaction B u v speed) (intrinsic r u K speed) w none =
      speed * (height K v (fun j => w (some j)) - w none) := by
  classical
  simp only [growth, Fintype.sum_option, interaction, intrinsic, height, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- Lifting preserves every old per-capita growth rate and makes the relay's
rate zero, including at lifts of boundary equilibria. -/
theorem lift_growth (x : ι → ℝ) :
    (∀ i, growth (interaction B u v speed) (intrinsic r u K speed)
        (lift K v x) (some i) = growth B r x i) ∧
    growth (interaction B u v speed) (intrinsic r u K speed) (lift K v x) none = 0 := by
  constructor
  · intro i
    rw [old_growth]
    simp [lift]
  · rw [relay_growth]
    simp [lift]

theorem lift_equilibrium_iff (x : ι → ℝ) :
    Equilibrium (interaction B u v speed) (intrinsic r u K speed) (lift K v x) ↔
      Equilibrium B r x := by
  obtain ⟨hold, hrelay⟩ := lift_growth B r u v K speed x
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · simpa only [hold, lift] using h (some i)
  · cases i with
    | none => simp [hrelay]
    | some i => simpa only [hold, lift] using h i

/-- All equilibria with a resident relay are precisely lifts. -/
theorem resident_equilibrium_iff {w : Option ι → ℝ} (hs : speed ≠ 0) (hw : w none ≠ 0) :
    Equilibrium (interaction B u v speed) (intrinsic r u K speed) w ↔
      ∃ x, w = lift K v x ∧ Equilibrium B r x := by
  constructor
  · intro he
    have h := he none
    rw [relay_growth] at h
    have hΔ := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hw)).resolve_left hs
    have heq : w = lift K v (fun j => w (some j)) := by
      funext i
      cases i with
      | none => exact (sub_eq_zero.mp hΔ).symm
      | some i => rfl
    refine ⟨_, heq, (lift_equilibrium_iff B r u v K speed _).mp ?_⟩
    rw [← heq]
    exact he
  · rintro ⟨x, rfl, he⟩
    exact (lift_equilibrium_iff B r u v K speed x).mpr he

theorem lift_positive_iff (x : ι → ℝ) :
    (∀ i, 0 < lift K v x i) ↔ (0 < height K v x ∧ ∀ i, 0 < x i) := by
  refine ⟨fun h => ⟨h none, fun i => h (some i)⟩, ?_⟩
  rintro ⟨hK,hx⟩ (_ | i)
  · exact hK
  · exact hx i

end
end Maths.SixSpeciesClassification.Relay
