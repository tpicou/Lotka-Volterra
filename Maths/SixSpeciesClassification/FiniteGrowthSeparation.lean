import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! A finite family of growth vectors has common strictly positive real
weights if every nonzero nonnegative mixture has a positive coordinate.
This is a separation theorem; it does not assume or prove the Profile A
mixture exclusion needed for its eventual application. -/
namespace Maths.SixSpeciesClassification.FiniteGrowthSeparation
open Set Filter Topology
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def mix (G : κ → ι → ℝ) : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun w := ∑ k, w k • G k
  map_add' w v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a w := by simp [mul_smul, Finset.smul_sum]

def simplex : Set (κ → ℝ) := {w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1}

private theorem simplex_compact : IsCompact (simplex (κ := κ)) := by
  have hc : IsClosed (simplex (κ := κ)) := by
    have h : IsClosed {w : κ → ℝ | ∀ k, 0 ≤ w k} := by
      have hc := isClosed_iInter (fun k : κ =>
        isClosed_le (continuous_const : Continuous (fun _ : κ → ℝ => (0:ℝ)))
          (continuous_apply k))
      simpa only [Set.iInter_ofPred] using hc
    exact h.inter (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset (s := Icc (0 : κ → ℝ) 1) isCompact_Icc hc
  intro w hw
  refine ⟨hw.1, fun k => ?_⟩
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset κ)) => hw.1 j)
    (Finset.mem_univ k)
  simpa only [hw.2, Pi.one_apply] using h

private theorem simplex_convex : Convex ℝ (simplex (κ := κ)) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro k
    exact add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- A strict finite cone exclusion gives one common positive linear functional.
The mixture hypothesis covers all nonnegative masses, including zeros. -/
theorem positive_weights_of_mixtures (G : κ → ι → ℝ)
    (escape : ∀ w : κ → ℝ, (∀ k, 0 ≤ w k) → 0 < ∑ k, w k →
      ∃ i, 0 < ∑ k, w k * G k i) :
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ k, 0 < ∑ i, p i * G k i := by
  classical
  let C := (mix G) '' simplex
  have hcont : Continuous (mix G) := by
    change Continuous (fun w : κ → ℝ => ∑ k, w k • G k)
    fun_prop
  have hdisj : Disjoint (Iic (0 : ι → ℝ)) C := by
    rw [Set.disjoint_left]
    intro x hx hC
    obtain ⟨w,hw,rfl⟩ := hC
    obtain ⟨i,hi⟩ := escape w hw.1 (by rw [hw.2]; norm_num)
    have hn := hx i
    change (∑ k, w k • G k) i ≤ 0 at hn
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hn
    linarith
  obtain ⟨f,u,v,hleft,huv,hright⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic (0 : ι → ℝ)) isClosed_Iic
    (simplex_convex.linear_image (mix G)) (simplex_compact.image hcont) hdisj
  have hu : 0 < u := by simpa using hleft (0 : ι → ℝ) (show (0 : ι → ℝ) ≤ 0 from le_rfl)
  let p : ι → ℝ := fun i => f (Pi.single i 1)
  have heval (x : ι → ℝ) : f x = ∑ i, p i * x i := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, smul_eq_mul, p, mul_comm]
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    by_contra! hn
    have ha : u / p i - 1 ≤ 0 := by
      have hd := div_nonpos_of_nonneg_of_nonpos hu.le hn.le
      linarith
    have hz : (u / p i - 1) • (Pi.single i (1:ℝ)) ∈ Iic (0 : ι → ℝ) := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using ha
      · simp [hj]
    have hh := hleft _ hz
    rw [map_smul] at hh
    change (u / p i - 1) * p i < u at hh
    rw [sub_mul, div_mul_cancel₀ _ hn.ne, one_mul] at hh
    linarith
  have hG : ∀ k, 0 < ∑ i, p i * G k i := by
    intro k
    have hm : G k ∈ C := by
      refine ⟨Pi.single k 1, ?_, ?_⟩
      · constructor
        · intro j; simp [Pi.single_apply]; split_ifs <;> norm_num
        · simp
      · simp [mix]
    have h := hright _ hm
    rw [heval] at h
    linarith
  have near : ∀ᶠ ε : ℝ in 𝓝 0, ∀ k, 0 < ∑ i, (p i + ε) * G k i := by
    apply Filter.eventually_all.mpr
    intro k
    have hc : Continuous (fun ε : ℝ => ∑ i, (p i + ε) * G k i) := by fun_prop
    have hzero : 0 < ∑ i, (p i + (0:ℝ)) * G k i := by simpa using hG k
    exact hc.continuousAt.eventually_const_lt hzero
  have near' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k, 0 < ∑ i, (p i + ε) * G k i :=
    near.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hall,hε⟩ := (near'.and self_mem_nhdsWithin).exists
  refine ⟨fun i => p i + ε, fun i => add_pos_of_nonneg_of_pos (hp i) hε, hall⟩

/-- The same separation applies to a selected subfamily, extending every
mixture by zero off that subfamily. No feasibility assumptions are dropped. -/
theorem positive_weights_of_selected_mixtures (G : κ → ι → ℝ) (P : κ → Prop)
    (escape : ∀ w : κ → ℝ, (∀ k, 0 ≤ w k) → (∀ k, ¬ P k → w k = 0) →
      0 < ∑ k, w k → ∃ i, 0 < ∑ k, w k * G k i) :
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ k, P k → 0 < ∑ i, p i * G k i := by
  classical
  have esc : ∀ w : {k // P k} → ℝ, (∀ k, 0 ≤ w k) → 0 < ∑ k, w k →
      ∃ i, 0 < ∑ k, w k * G k.val i := by
    intro w hw hsum
    let W : κ → ℝ := fun k => if h : P k then w ⟨k,h⟩ else 0
    have hW (k) : 0 ≤ W k := by dsimp [W]; split <;> simp_all
    have hout (k) (hk : ¬ P k) : W k = 0 := by simp [W,hk]
    have heq : ∑ k, W k = ∑ k, w k :=
      Finset.sum_congr_set {k | P k} W w
        (fun k hk => by change P k at hk; simp [W,hk]) hout
    obtain ⟨i,hi⟩ := escape W hW hout (heq.symm ▸ hsum)
    refine ⟨i, ?_⟩
    have hg : (∑ k, W k * G k i) = ∑ k : {k // P k}, w k * G k.val i :=
      Finset.sum_congr_set {k | P k} (fun k => W k * G k i)
        (fun k => w k * G k.val i)
        (fun k hk => by change P k at hk; simp [W,hk])
        (fun k hk => by change ¬ P k at hk; simp [W,hk])
    rwa [hg] at hi
  obtain ⟨p,hp,hg⟩ := positive_weights_of_mixtures (fun k : {k // P k} => G k.val) esc
  exact ⟨p,hp,fun k hk => hg ⟨k,hk⟩⟩

end
end Maths.SixSpeciesClassification.FiniteGrowthSeparation
