import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Local algebra for the forced communities in the 66290 sign pattern.

The resident pair outside the added coordinates is assumed unchanged. The
matrix-specific zero entries and graph-edge conditions are given explicitly
in `research/six-species-classification/FORCED-COMMUNITIES.md`.
-/
namespace Maths.SixSpeciesClassification.ForcedCommunities

/-- If removing a resident leaves the other populations unchanged, its
growth after removal is the positive self-limitation term it previously offset. -/
theorem omitted_resident_invades (d x growth : ℝ)
    (hd : 0 < d) (hx : 0 < x) (heq : growth - d * x = 0) :
    growth = d * x ∧ 0 < growth := by
  constructor
  · linarith
  · nlinarith [mul_pos hd hx]

/-- Exact numerators for the two interacting coordinates. -/
theorem pair_numerators (c g u v p r : ℝ)
    (h₁ : u + c * v = p) (h₂ : v - g * u = r) :
    p - c * r = (1 + c * g) * u ∧
      r + g * p = (1 + c * g) * v := by
  constructor
  · linear_combination -h₁ + c * h₂
  · linear_combination -h₂ - g * h₁

/-- The positive determinant yields the exact joint equilibrium. -/
theorem pair_solution (c g u v p r : ℝ) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (h₁ : u + c * v = p) (h₂ : v - g * u = r) :
    u = (p - c * r) / (1 + c * g) ∧
      v = (r + g * p) / (1 + c * g) := by
  have hd : 0 < 1 + c * g := by positivity
  obtain ⟨hu, hv⟩ := pair_numerators c g u v p r h₁ h₂
  constructor
  · apply (eq_div_iff hd.ne').2
    nlinarith only [hu]
  · apply (eq_div_iff hd.ne').2
    nlinarith only [hv]

/-- A positive joint equilibrium gives both singleton invasion gains.
This does not assert positivity of the source growth r. -/
theorem pair_invasion_gains (c g u v p r : ℝ)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (hu : 0 < u) (hv : 0 < v)
    (h₁ : u + c * v = p) (h₂ : v - g * u = r) :
    0 < p - c * r ∧ 0 < r + g * p := by
  obtain ⟨hp, hr⟩ := pair_numerators c g u v p r h₁ h₂
  constructor
  · rw [hp]
    positivity
  · rw [hr]
    positivity

def firstGrowth (c p u v : ℝ) : ℝ := p - u - c * v
def secondGrowth (g r u v : ℝ) : ℝ := r + g * u - v

/-- The two singleton equilibria and the exact growth of their missing coordinate. -/
theorem singleton_growth_formulas (c g p r : ℝ) :
    firstGrowth c p p 0 = 0 ∧ secondGrowth g r p 0 = r + g * p ∧
      firstGrowth c p 0 r = p - c * r ∧ secondGrowth g r 0 r = 0 := by
  simp [firstGrowth, secondGrowth]

/-- Explicit p>0 and r>0 certify both singleton communities. Positivity of
the joint equilibrium alone is not used to infer the required r>0 premise. -/
theorem feasible_singleton_additions (c g u v p r : ℝ)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (hu : 0 < u) (hv : 0 < v)
    (hp : 0 < p) (hr : 0 < r)
    (h₁ : u + c * v = p) (h₂ : v - g * u = r) :
    (0 < p ∧ firstGrowth c p p 0 = 0 ∧ 0 < secondGrowth g r p 0) ∧
      (0 < r ∧ 0 < firstGrowth c p 0 r ∧ secondGrowth g r 0 r = 0) := by
  obtain ⟨hgain₁, hgain₂⟩ := pair_invasion_gains c g u v p r hc hg hu hv h₁ h₂
  constructor
  · exact ⟨hp, by simp [firstGrowth], by simpa [secondGrowth] using hgain₂⟩
  · exact ⟨hr, by simpa [firstGrowth] using hgain₁, by simp [secondGrowth]⟩

/-- Inserting an intermediate vertex on a path between vertices with a return
path keeps it mutually reachable from both endpoints. Apply this to graph reachability. -/
theorem intermediate_mutually_reachable {α : Type*} (reach : α → α → Prop)
    (htrans : ∀ {x y z : α}, reach x y → reach y z → reach x z) {a b v : α}
    (hav : reach a v) (hvb : reach v b) (hba : reach b a) :
    reach a v ∧ reach v a ∧ reach b v ∧ reach v b :=
  ⟨hav, htrans hvb hba, htrans hba hav, hvb⟩

end Maths.SixSpeciesClassification.ForcedCommunities
