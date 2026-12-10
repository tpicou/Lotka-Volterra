import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas

/-! Common statement of ecological permanence for a finite system.
Rows receive interactions from columns. Time is forward, including zero.
The bounds may depend on the realization and growth vector. -/
namespace Maths.LotkaVolterra
open Filter

variable {I : Type*} [Fintype I]

def growth (A : I → I → ℝ) (r z : I → ℝ) (i : I) : ℝ :=
  r i + ∑ j, A i j * z j

def Solution (A : I → I → ℝ) (r : I → ℝ) (x : ℝ → I → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => x s i) (x t i * growth A r (x t) i) t

def SameSigns (A B : I → I → ℝ) : Prop :=
  ∀ i j, (A i j < 0 ↔ B i j < 0) ∧ (0 < A i j ↔ 0 < B i j)

def Permanent (A : I → I → ℝ) (r : I → ℝ) : Prop :=
  (∀ z : I → ℝ, (∀ i, 0 < z i) → ∃ x, x 0 = z ∧ Solution A r x ∧
    ∀ t ≥ 0, ∀ i, 0 < x t i) ∧
  ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ ∀ x, (∀ i, 0 < x 0 i) → Solution A r x →
    ∀ᶠ t : ℝ in atTop, ∀ i, lo ≤ x t i ∧ x t i ≤ hi

def QualitativelyPermanent (A : I → I → ℝ) : Prop :=
  ∀ B, SameSigns B A → ∀ r : I → ℝ,
    (∃ z : I → ℝ, (∀ i, 0 < z i) ∧ ∀ i, growth B r z i = 0) → Permanent B r

end Maths.LotkaVolterra
