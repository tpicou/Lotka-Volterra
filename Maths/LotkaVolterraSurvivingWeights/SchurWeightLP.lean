import Maths.LotkaVolterraSurvivingWeights.SchurWeights

/-! Finite linear feasibility tests for Schur weight inheritance, including
degenerate principal supports. All coefficients below come from the source. -/
namespace Maths.LotkaVolterraRelayReduction.SchurWeights.Blocks
open Maths.SixSpeciesClassification.ResidentMeanBridge
noncomputable section
variable {K E : Type*} [Fintype K] [Fintype E] [DecidableEq K] (D : Blocks K E)

/-- Homogenized retained rates. -/
def keptH (c : ℝ) (X : K → ℝ) (Z : E → ℝ) (i : K) :=
  affineGrowth D.A (fun j => c * D.r j) X i + D.outgoing Z i

/-- Homogenized eliminated rates. -/
def removedH (c : ℝ) (X : K → ℝ) (Z : E → ℝ) :=
  D.pivot Z - (-(c • D.b) + ∑ j, X j • (-D.incoming j))

omit [Fintype E] [DecidableEq K] in
private theorem keptH_scale (c : ℝ) (x : K → ℝ) (z : E → ℝ) (i : K) :
    D.keptH c (c • x) (c • z) i = c * D.kept x z i := by
  simp only [keptH, kept, affineGrowth, map_smul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm (D.A i _) c, ← Finset.mul_sum, mul_add]

omit [Fintype E] [DecidableEq K] in
private theorem removedH_scale (c : ℝ) (x : K → ℝ) (z : E → ℝ) :
    D.removedH c (c • x) (c • z) = c • D.removed x z := by
  simp only [removedH, removed, rhs, smul_sub, smul_add, Finset.smul_sum, smul_neg,
    map_smul, Pi.smul_apply, smul_eq_mul, smul_smul]

/-- One ordinary linear feasibility problem for fixed weights, support and
negative eliminated index. The variables are the scale and the two state
vectors. Every inequality is weak. -/
def BadLP (T : Finset K) (a : E) (w : K → ℝ) (c : ℝ) (X : K → ℝ) (Z : E → ℝ) : Prop :=
  1 ≤ c ∧ (∀ i ∈ T, 1 ≤ X i ∧ D.keptH c X Z i = 0) ∧
  (∀ i ∉ T, X i = 0) ∧ Z a ≤ -1 ∧ D.removedH c X Z = 0 ∧
  ∑ i, w i * D.keptH c X Z i ≤ 0

omit [Fintype E] [DecidableEq K] in
private theorem score_scale (w : K → ℝ) (c : ℝ) (x : K → ℝ) (z : E → ℝ) :
    (∑ i, w i * D.keptH c (c • x) (c • z) i) = c * ∑ i, w i * D.kept x z i := by
  simp only [D.keptH_scale, mul_left_comm (w _) c, Finset.mul_sum]

omit [Fintype E] [DecidableEq K] in
/-- A signed failure witness can be rescaled to satisfy unit weak bounds.
The construction also covers the empty retained support. -/
private theorem lp_of_witness (S : Finset K) (w : K → ℝ) (x : K → ℝ) (z : E → ℝ)
    (hs : D.Signed S x z) (a : E) (neg : z a < 0) (score : ∑ i, w i * D.kept x z i ≤ 0) :
    ∃ T : Finset K, ¬ S ⊆ T ∧ ∃ c X Z, D.BadLP T a w c X Z := by
  classical
  let T := Finset.univ.filter (fun i => 0 < x i)
  have mem (i : K) : i ∈ T ↔ 0 < x i := by simp [T]
  obtain ⟨nonneg, ⟨k,hk,zero⟩, eq, hz⟩ := hs
  let u := ∑ i ∈ T, 1 / x i
  have term (i : K) (hi : i ∈ T) : 0 ≤ 1 / x i := (one_div_pos.mpr ((mem i).mp hi)).le
  have hu : 0 ≤ u := Finset.sum_nonneg term
  let c := 1 + 1 / (-z a) + u
  have invpos : 0 < 1 / (-z a) := one_div_pos.mpr (neg_pos.mpr neg)
  have hc : 1 ≤ c := by dsimp [c]; linarith
  refine ⟨T, fun h => ?_, c, c • x, c • z, hc, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos := (mem k).mp (h hk)
    linarith
  · intro i hi
    have pos := (mem i).mp hi
    have hterm : 1 / x i ≤ u := Finset.single_le_sum term hi
    have bound : 1 / x i ≤ c := by dsimp [c]; linarith
    exact ⟨(div_le_iff₀ pos).mp bound, by
      rw [D.keptH_scale, (mul_eq_zero.mp (eq i)).resolve_left pos.ne', mul_zero]⟩
  · intro i hi
    have hzero := le_antisymm (le_of_not_gt (fun h => hi ((mem i).2 h))) (nonneg i)
    simp [hzero]
  · have bound : 1 / (-z a) ≤ c := by dsimp [c]; linarith
    change c * z a ≤ -1
    linarith [(div_le_iff₀ (neg_pos.mpr neg)).mp bound]
  · rw [D.removedH_scale, hz, smul_zero]
  · rw [D.score_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) score

omit [Fintype E] in
private theorem witness_of_lp (S T : Finset K) (miss : ¬ S ⊆ T) (a : E) (w : K → ℝ)
    (c : ℝ) (X : K → ℝ) (Z : E → ℝ) (lp : D.BadLP T a w c X Z) :
    ∃ x z, D.Signed S x z ∧ (∃ a, z a < 0) ∧ ∑ i, w i * D.kept x z i ≤ 0 := by
  obtain ⟨hc, res, out, neg, rz, score⟩ := lp
  have cp : 0 < c := by linarith
  let x := c⁻¹ • X
  let z := c⁻¹ • Z
  have hX : c • x = X := by simp [x, smul_smul, cp.ne']
  have hZ : c • z = Z := by simp [z, smul_smul, cp.ne']
  have keep (i : K) : D.keptH c X Z i = c * D.kept x z i := by
    simpa only [hX, hZ] using D.keptH_scale c x z i
  have outside (i : K) (hi : i ∉ T) : x i = 0 := by simp [x, out i hi]
  have positive (i : K) (hi : i ∈ T) : 0 < x i :=
    mul_pos (inv_pos.mpr cp) (lt_of_lt_of_le zero_lt_one (res i hi).1)
  obtain ⟨k,hk,hout⟩ := Finset.not_subset.mp miss
  refine ⟨x,z, ⟨fun i => ?_, ⟨k,hk,outside k hout⟩, fun i => ?_, ?_⟩,
    ⟨a,mul_neg_of_pos_of_neg (inv_pos.mpr cp) (by linarith : Z a < 0)⟩, ?_⟩
  · by_cases hi : i ∈ T
    · exact (positive i hi).le
    · exact (outside i hi).ge
  · by_cases hi : i ∈ T
    · have h := (res i hi).2
      rw [keep] at h
      simp [(mul_eq_zero.mp h).resolve_left cp.ne']
    · simp [outside i hi]
  · have h := D.removedH_scale c x z
    rw [hX, hZ, rz] at h
    exact (smul_eq_zero.mp h.symm).resolve_left cp.ne'
  · have h := D.score_scale w c x z
    rw [hX, hZ] at h
    rw [h] at score
    exact le_of_not_gt (fun pos => (not_lt_of_ge score) (mul_pos cp pos))

/-- Failure is equivalent to feasibility of one of finitely many linear
systems. No determinant on a retained support needs to be nonzero. -/
theorem survives_iff_LP_infeasible (S : Finset K) (w : K → ℝ) (U : Finset (K ⊕ E))
    (targets : ∀ i ∈ S, Sum.inl i ∈ U) (v : E → ℝ)
    (source : Certificate D.sourceRate U (Sum.elim w v)) :
    Certificate (affineGrowth D.reducedA D.reducedR) S w ↔
      ∀ T : Finset K, ¬ S ⊆ T → ∀ a : E, ¬ ∃ c X Z, D.BadLP T a w c X Z := by
  classical
  constructor
  · intro cert T miss a ⟨c,X,Z,lp⟩
    exact ((D.failure_iff_witness S w U targets v source).2
      (D.witness_of_lp S T miss a w c X Z lp)) cert
  · intro infeasible
    by_contra bad
    obtain ⟨x,z,hs,⟨a,neg⟩,score⟩ := (D.failure_iff_witness S w U targets v source).1 bad
    obtain ⟨T,miss,feasible⟩ := D.lp_of_witness S w x z hs a neg score
    exact infeasible T miss a feasible

end
end Maths.LotkaVolterraRelayReduction.SchurWeights.Blocks
