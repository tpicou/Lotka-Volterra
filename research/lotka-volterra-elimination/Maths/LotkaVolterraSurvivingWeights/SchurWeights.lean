import Maths.LotkaVolterraRelayReduction.SelectivePersistence
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Exact persistence-weight inheritance for a nonsingular Schur block. -/
namespace Maths.LotkaVolterraRelayReduction.SchurWeights
open Maths.SixSpeciesClassification.ResidentMeanBridge
noncomputable section

variable {K E : Type*} [Fintype K]

/-- The four source interaction blocks, including an invertible eliminated block. -/
structure Blocks (K E : Type*) where
  r : K → ℝ
  b : E → ℝ
  A : K → K → ℝ
  incoming : K → E → ℝ
  outgoing : (E → ℝ) →ₗ[ℝ] (K → ℝ)
  pivot : (E → ℝ) ≃ₗ[ℝ] (E → ℝ)

namespace Blocks
variable (D : Blocks K E)

/-- Right-hand side of the eliminated resident equations. -/
def rhs (x : K → ℝ) : E → ℝ := -D.b + ∑ j, x j • (-D.incoming j)
def height (x : K → ℝ) : E → ℝ := D.pivot.symm (D.rhs x)
def removed (x : K → ℝ) (z : E → ℝ) := D.pivot z - D.rhs x
def kept (x : K → ℝ) (z : E → ℝ) (i : K) := affineGrowth D.A D.r x i + D.outgoing z i
def reducedR (i : K) := D.r i + D.outgoing (D.pivot.symm (-D.b)) i
def reducedA (i j : K) := D.A i j + D.outgoing (D.pivot.symm (-D.incoming j)) i

theorem nullcline_iff (x : K → ℝ) (z : E → ℝ) :
    D.removed x z = 0 ↔ z = D.height x := by
  rw [removed, sub_eq_zero]
  exact ⟨fun h => D.pivot.injective (by simpa [height] using h),
    fun h => by simp [h, height]⟩

theorem rate_at_lift (x : K → ℝ) (i : K) :
    D.kept x (D.height x) i = affineGrowth D.reducedA D.reducedR x i := by
  simp only [kept, height, rhs, map_add, map_sum, map_smul, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, affineGrowth, reducedR, reducedA,
    add_mul, Finset.sum_add_distrib]
  simp_rw [mul_comm (x _)]
  ring

/-- A boundary equilibrium with nonnegative retained coordinates. The deleted
coordinates are signed and satisfy their resident equations even at abundance zero. -/
def Signed (S : Finset K) (x : K → ℝ) (z : E → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∃ i ∈ S, x i = 0) ∧
    (∀ i, x i * D.kept x z i = 0) ∧ D.removed x z = 0
end Blocks

/-- Weighted invasion at every physical fixed point missing a target. Weights
outside the target can be set to zero for a selected-species certificate. -/
def Certificate {I : Type*} [Fintype I] (g : (I → ℝ) → I → ℝ)
    (S : Finset I) (w : I → ℝ) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∃ i ∈ S, x i = 0) →
    (∀ i, x i * g x i = 0) → 0 < ∑ i, w i * g x i

namespace Blocks
variable (D : Blocks K E) (S : Finset K) (w : K → ℝ)

def sourceRate (y : K ⊕ E → ℝ) : K ⊕ E → ℝ :=
  Sum.elim (D.kept (y ∘ Sum.inl) (y ∘ Sum.inr)) (D.removed (y ∘ Sum.inl) (y ∘ Sum.inr))

/-- Build the blocks from a single ordinary interaction matrix, partitioned
into retained and eliminated species. Only the eliminated determinant is tested. -/
def ofMatrix [Fintype E] [DecidableEq E] (A : Matrix (K ⊕ E) (K ⊕ E) ℝ)
    (r : K ⊕ E → ℝ) (hd : (A.submatrix Sum.inr Sum.inr).det ≠ 0) : Blocks K E where
  r := r ∘ Sum.inl
  b := r ∘ Sum.inr
  A := A.submatrix Sum.inl Sum.inl
  incoming := fun j a => A (.inr a) (.inl j)
  outgoing := (A.submatrix Sum.inl Sum.inr).mulVecLin
  pivot := (A.submatrix Sum.inr Sum.inr).toLinearEquiv'
    (((A.submatrix Sum.inr Sum.inr).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)).nonempty_invertible.some)

theorem ofMatrix_rates [Fintype E] [DecidableEq E] (A : Matrix (K ⊕ E) (K ⊕ E) ℝ)
    (r : K ⊕ E → ℝ) (hd : (A.submatrix Sum.inr Sum.inr).det ≠ 0) :
    (ofMatrix A r hd).sourceRate = affineGrowth A r := by
  funext y i
  cases i with
  | inl i =>
    change r (.inl i) + (∑ j : K, A (.inl i) (.inl j) * y (.inl j)) +
      (∑ j : E, A (.inl i) (.inr j) * y (.inr j)) = r (.inl i) + ∑ j, A (.inl i) j * y j
    rw [Fintype.sum_sum_type]
    ring
  | inr a =>
    change (∑ j : E, A (.inr a) (.inr j) * y (.inr j)) -
      (-(r (.inr a)) + (∑ j : K, y (.inl j) • (-(fun e : E => A (.inr e) (.inl j)))) a) =
        r (.inr a) + ∑ j, A (.inr a) j * y j
    simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
    simp_rw [mul_comm (y (.inl _))]
    ring

/-- The additional inequalities use only the original blocks and signed
solutions of the original resident equations. -/
def NegativeCuts : Prop := ∀ x z, D.Signed S x z → (∃ a, z a < 0) →
  0 < ∑ i, w i * D.kept x z i

theorem certificate_iff_signed :
    Certificate (affineGrowth D.reducedA D.reducedR) S w ↔
      ∀ x z, D.Signed S x z → 0 < ∑ i, w i * D.kept x z i := by
  constructor
  · intro cert x z ⟨hn, hm, eq, hz⟩
    obtain rfl := (D.nullcline_iff x z).mp hz
    simpa only [D.rate_at_lift] using cert x hn hm (by simpa only [D.rate_at_lift] using eq)
  · intro h x hn hm eq
    simpa only [D.rate_at_lift] using h x (D.height x)
      ⟨hn, hm, by simpa only [D.rate_at_lift] using eq, (D.nullcline_iff _ _).2 rfl⟩

/-- For a source certificate, the strict half-spaces from negative lifts are
both necessary and sufficient. Removed weights can take any values. -/
theorem survives_iff_negative [Fintype E] (U : Finset (K ⊕ E))
    (targets : ∀ i ∈ S, Sum.inl i ∈ U) (v : E → ℝ)
    (source : Certificate D.sourceRate U (Sum.elim w v)) :
    Certificate (affineGrowth D.reducedA D.reducedR) S w ↔ D.NegativeCuts S w := by
  rw [D.certificate_iff_signed]
  constructor
  · exact fun h x z hs _ => h x z hs
  · intro negative x z hs
    by_cases bad : ∃ a, z a < 0
    · exact negative x z hs bad
    obtain ⟨hn, ⟨k,hk,hzero⟩, eq, hz⟩ := hs
    let y := Sum.elim x z
    have yn : ∀ i, 0 ≤ y i := fun i => Sum.recOn i hn (fun a => le_of_not_gt (fun h => bad ⟨a,h⟩))
    have dr (a : E) : D.removed x z a = 0 := congrFun hz a
    have yeq : ∀ i, y i * D.sourceRate y i = 0 := by
      intro i
      cases i with
      | inl i => exact eq i
      | inr a => change z a * D.removed x z a = 0; rw [dr, mul_zero]
    have positive := source y yn ⟨.inl k, targets k hk, hzero⟩ yeq
    rw [Fintype.sum_sum_type] at positive
    change 0 < (∑ i, w i * D.kept x z i) + ∑ a, v a * D.removed x z a at positive
    simpa only [dr, mul_zero, Finset.sum_const_zero, add_zero] using positive

/-- A failed inheritance test has a concrete negative-lift witness whose
weighted score is nonpositive. -/
theorem failure_iff_witness [Fintype E] (U : Finset (K ⊕ E))
    (targets : ∀ i ∈ S, Sum.inl i ∈ U) (v : E → ℝ)
    (source : Certificate D.sourceRate U (Sum.elim w v)) :
    ¬ Certificate (affineGrowth D.reducedA D.reducedR) S w ↔
      ∃ x z, D.Signed S x z ∧ (∃ a, z a < 0) ∧ ∑ i, w i * D.kept x z i ≤ 0 := by
  classical
  rw [D.survives_iff_negative S w U targets v source]
  unfold NegativeCuts
  push Not
  rfl
end Blocks

/-- Identity reduction on any LV model, with an empty eliminated block. -/
def noDeletion (A : K → K → ℝ) (r : K → ℝ) : Blocks K Empty where
  r := r
  b := 0
  A := A
  incoming := 0
  outgoing := 0
  pivot := LinearEquiv.refl ℝ _

omit [Fintype K] in
@[simp] theorem noDeletion_A (A : K → K → ℝ) (r : K → ℝ) :
    (noDeletion A r).reducedA = A := by ext i j; simp [Blocks.reducedA, noDeletion]
omit [Fintype K] in
@[simp] theorem noDeletion_r (A : K → K → ℝ) (r : K → ℝ) :
    (noDeletion A r).reducedR = r := by ext i; simp [Blocks.reducedR, noDeletion]

theorem noDeletion_cuts (A : K → K → ℝ) (r : K → ℝ) (S : Finset K) (w : K → ℝ) :
    (noDeletion A r).NegativeCuts S w := fun _ _ _ ⟨a,_⟩ => a.elim

end
end Maths.LotkaVolterraRelayReduction.SchurWeights
