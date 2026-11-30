import Maths.SixSpeciesClassification.PositiveEquilibriumNormalization
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Balancing the receiver on a nested pair of resident equilibria in H10. -/
namespace Maths.SixSpeciesClassification.NestedBalance
open Finset Matrix PositiveEquilibriumNormalization
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Erasing the added coordinate recovers the smaller resident equilibrium.
The principal determinant hypothesis is local to the smaller face. -/
theorem nested_equilibria (r : ι → ℝ) (B : ι → ι → ℝ) (L : Finset ι)
    (j : ι) (xL xU : ι → ℝ)
    (hU : ∀ k, k ∉ insert j L → xU k = 0)
    (hrows : ∀ i ∈ L, growth B r xU i = 0)
    (hcol : ∀ i ∈ L, B i j = 0)
    (hL : ∀ k, k ∉ L → xL k = 0) (hLrows : ∀ i ∈ L, growth B r xL i = 0)
    (hdet : (Matrix.of (fun i k : L => B i k)).det ≠ 0) :
    (∀ i, xU i - xL i = if i = j then xU j else 0) ∧
    (∀ i, growth B r xU i - growth B r xL i = B i j * xU j) := by
  let z := fun k => if k = j then 0 else xU k
  have hz (i : ι) : growth B r xU i - growth B r z i = B i j * xU j := by
    unfold growth
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp [z]
    · intro k _ hkj
      simp [z, hkj]
    · simp
  have hzoff : ∀ k, k ∉ L → z k = 0 := by
    intro k hk
    by_cases h : k = j
    · simp [z, h]
    · simp [z, h, hU k (by simpa [h] using hk)]
  have hzon : ∀ i ∈ L, growth B r z i = 0 := by
    intro i hi
    specialize hz i
    rw [hrows i hi, hcol i hi] at hz
    linarith
  let A := Matrix.of (fun i k : L => B i k)
  have restrict (q : ι → ℝ) (off : ∀ k, k ∉ L → q k = 0) (i : L) :
      (A *ᵥ (fun k : L => q k)) i = ∑ k, B i k*q k := by
    change (∑ k : L, B i k*q k) = _
    rw [Finset.sum_coe_sort L (fun k => B i k*q k)]
    exact Finset.sum_subset (Finset.subset_univ L) (fun k _ hk => by simp [off k hk])
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
  have coords : (fun k : L => z k) = (fun k : L => xL k) := by
    apply hinj
    funext i
    rw [restrict z hzoff, restrict xL hL]
    have h₁ := hzon i i.property
    have h₂ := hLrows i i.property
    unfold growth at h₁ h₂
    linarith
  have eq : z = xL := by
    funext k
    by_cases hk : k ∈ L
    · exact congrFun coords ⟨k,hk⟩
    · rw [hzoff _ hk,hL _ hk]
  subst xL
  exact ⟨fun i => by by_cases h : i = j <;> simp [z, h], hz⟩

/-- The same faces retain positive pair masses, saturation, and a balanced
receiver. Positive abundance denominators preserve the indicated signs. -/
def Balanced {T : Type*} [Fintype T] (j h : ι) (u v : ℝ)
    (xL xU gL gU : ι → ℝ) (w : T → ℝ) (x g : T → ι → ℝ) : Prop :=
    ∃ u' v' : ℝ, 0 < u' ∧ 0 < v' ∧ u' + v' = u + v ∧ v ≤ v' ∧
      (∀ i, u'*gL i + v'*gU i + ∑ k, w k * g k i ≤ 0) ∧
      u'*gL h + v'*gU h + ∑ k, w k * g k h = 0 ∧
      ∀ i (den : ℝ), 0 < den →
        let m := (u'*xL i*gL h + v'*xU i*gU h + ∑ k, w k * x k i * g k h) / den
        (i = j → 0 < m) ∧ (i ≠ j → m = 0)

omit [Fintype ι] in
/-- The other selected equilibria are indexed by T. Their masses and populations
are arbitrary because the receiver is resident on every one of them. The final
two conclusions give the abundance-weighted mean on any occupied coordinate. -/
theorem balance {T : Type*} [Fintype T]
    (j h : ι) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (xL xU gL gU : ι → ℝ) (w : T → ℝ) (x g : T → ι → ℝ)
    (hdisp : ∀ i, xU i - xL i = if i = j then xU j else 0)
    (hj : 0 < xU j) (hb : 0 < gU h)
    (hother : ∀ k, g k h = 0) (hcol : ∀ i, i ≠ h → gU i ≤ gL i)
    (sat : ∀ i, u*gL i + v*gU i + ∑ k, w k * g k i ≤ 0) :
    Balanced j h u v xL xU gL gU w x g := by
  have hs := sat h
  simp [hother] at hs
  have hneg : gL h < 0 := by
    by_contra! hn
    linarith [mul_nonneg hu.le hn, mul_pos hv hb]
  let a := -gL h
  let b := gU h
  have ha : 0 < a := neg_pos.mpr hneg
  have hab : 0 < a+b := add_pos ha hb
  let U := (u+v)*b/(a+b)
  let V := (u+v)*a/(a+b)
  have hU : 0 < U := div_pos (mul_pos (add_pos hu hv) hb) hab
  have hV : 0 < V := div_pos (mul_pos (add_pos hu hv) ha) hab
  have total : U+V=u+v := by dsimp [U,V]; field_simp; ring
  have move : v ≤ V := by
    apply (le_div_iff₀ hab).mpr
    dsimp [a,b]
    linarith
  have bal : U*gL h + V*gU h = 0 := by
    have e : gL h = -a := by simp [a]
    change U*gL h + V*b = 0
    rw [e]
    dsimp [U,V]
    ring
  refine ⟨U,V,hU,hV,total,move,?_,by simpa [hother] using bal,?_⟩
  · intro i
    by_cases hi : i = h
    · subst i; simp [hother, bal]
    · have loss := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr move)
          (sub_nonpos.mpr (hcol i hi))
      have mass : U = u - (V-v) := by linarith
      rw [mass]
      linarith only [sat i, loss]
  · intro i den hd
    dsimp only
    have identity : U*xL i*gL h + V*xU i*gU h = V*gU h*(xU i-xL i) := by
      linarith only [congrArg (fun z : ℝ => z*xL i) bal]
    simp only [hother, mul_zero, Finset.sum_const_zero, add_zero, identity, hdisp i]
    constructor
    · intro he
      simp only [he, ite_true]
      exact div_pos (mul_pos (mul_pos hV hb) hj) hd
    · intro hn
      simp [hn]

/-- An occupied coordinate has a strictly positive denominator after the
transfer, including when it occurs only outside the nested pair. -/
theorem occupied_abundance {T : Type*} [Fintype T] (u v xL xU : ℝ) (w x : T → ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : ∀ k, 0 < w k)
    (hl : 0 ≤ xL) (hr : 0 ≤ xU) (hx : ∀ k, 0 ≤ x k)
    (occ : 0 < xL ∨ 0 < xU ∨ ∃ k, 0 < x k) :
    0 < u*xL + v*xU + ∑ k, w k*x k := by
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun k _ => mul_nonneg (hw k).le (hx k))
  rcases occ with H|H|⟨k,H⟩
  · linarith [mul_pos hu H, mul_nonneg hv.le hr]
  · linarith [mul_pos hv H, mul_nonneg hu.le hl]
  · classical
    have hsingle := Finset.single_le_sum (f := fun k => w k*x k)
      (fun k _ => mul_nonneg (hw k).le (hx k)) (Finset.mem_univ k)
    linarith [mul_pos (hw k) H, mul_nonneg hu.le hl, mul_nonneg hv.le hr]

/-- The H10 physical hypotheses imply the full reweighting result. The
remaining selected faces only need the receiver's resident equation. -/
theorem physical_balance {T : Type*} [Fintype T] (r : ι → ℝ) (B : ι → ι → ℝ)
    (L : Finset ι) (j h : ι) (xL xU : ι → ℝ) (x : T → ι → ℝ)
    (u v : ℝ) (w : T → ℝ) (hu : 0 < u) (hv : 0 < v)
    (hL : ∀ k, k ∉ L → xL k = 0) (hU : ∀ k, k ∉ insert j L → xU k = 0)
    (hrL : ∀ i ∈ L, growth B r xL i = 0) (hrU : ∀ i ∈ L, growth B r xU i = 0)
    (hcol : ∀ i ∈ L, B i j = 0)
    (hdet : (Matrix.of (fun i k : L => B i k)).det ≠ 0)
    (hj : 0 < xU j) (hb : 0 < growth B r xU h) (signs : ∀ i, i ≠ h → B i j ≤ 0)
    (hother : ∀ k, growth B r (x k) h = 0)
    (sat : ∀ i, u*growth B r xL i+v*growth B r xU i+∑ k, w k*growth B r (x k) i ≤ 0) :
    Balanced j h u v xL xU (growth B r xL) (growth B r xU) w x (fun k => growth B r (x k)) := by
  obtain ⟨disp,rates⟩ := nested_equilibria r B L j xL xU hU hrU hcol hL hrL hdet
  exact balance j h u v hu hv _ _ _ _ w x _ disp hj hb hother (fun i hi =>
    sub_nonpos.mp ((rates i).trans_le (mul_nonpos_of_nonpos_of_nonneg (signs i hi) hj.le))) sat

end Maths.SixSpeciesClassification.NestedBalance
