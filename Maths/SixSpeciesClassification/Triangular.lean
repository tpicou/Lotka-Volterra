import Maths.Counterexample.Counterexample

/-! Qualitative permanence on acyclic off-diagonal interaction graphs. -/

open Set Filter Topology MeasureTheory

namespace Maths.SixSpeciesClassification
open Maths.Counterexample
noncomputable section

/-- A rank strictly increases along each off-diagonal interaction. -/
def RankedSupport (A : Interaction) (rank : Fin 6 → ℕ) : Prop :=
  ∀ i j, j ≠ i → A i j ≠ 0 → rank j < rank i

/-- An eventual scalar differential inequality yields every strict upper bound
above its comparison equilibrium. -/
theorem linear_upper {y d : ℝ → ℝ} {a k u : ℝ} (ha : 0 < a) (hku : k < u)
    (hd : ∀ᶠ t in atTop, HasDerivAt y (d t) t ∧ d t ≤ -a * (y t - k)) :
    ∀ᶠ t in atTop, y t < u := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hd
  let w (t : ℝ) := (y t - k) * Real.exp (a*t)
  have hw (t : ℝ) (ht : T ≤ t) : HasDerivAt w
      ((d t + a * (y t - k)) * Real.exp (a*t)) t := by
    convert (((hT t ht).1.sub_const k).mul (((hasDerivAt_id t).const_mul a).exp)) using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  have hanti : AntitoneOn w (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (hw t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hw t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hw t (interior_subset ht)).deriv]
      apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
      linarith [(hT t (interior_subset ht)).2]
  have hlim : Tendsto (fun t : ℝ => k + w T * Real.exp (-(a*t))) atTop (𝓝 k) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
    simpa using (h.const_mul (w T)).const_add k
  filter_upwards [eventually_ge_atTop T, (tendsto_order.mp hlim).2 u hku] with t ht hu
  have h := hanti (a := T) (b := t) (by simp) (by simpa using ht) ht
  change (y t - k) * Real.exp (a*t) ≤ w T at h
  have he := (le_div_iff₀ (Real.exp_pos (a*t))).mpr h
  rw [Real.exp_neg, ← div_eq_mul_inv] at hu
  linarith

private theorem reciprocal_limit {v a : ℝ → ℝ} {b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    (ha : Tendsto a atTop (𝓝 l)) (hv : ∀ᶠ t in atTop, 0 < v t)
    (hd : ∀ᶠ t in atTop, HasDerivAt v (b - a t * v t) t) :
    Tendsto v atTop (𝓝 (b/l)) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    by_cases hu₀ : u ≤ 0
    · exact hv.mono fun t ht => lt_of_le_of_lt hu₀ ht
    obtain ⟨k, huk, hkl⟩ := exists_between hu
    have hk : 0 < k := lt_trans (lt_of_not_ge hu₀) huk
    have hcut : l < b/k := (lt_div_iff₀ hk).mpr (by
      have h := (lt_div_iff₀ hl).mp hkl
      linarith [mul_comm k l])
    have hbound : ∀ᶠ t in atTop, -v t < -u := by
      apply linear_upper (y := fun t => -v t) (d := fun t => -(b-a t*v t))
        (a := b/k) (k := -k) (div_pos hb hk) (neg_lt_neg huk)
      filter_upwards [hd, hv, (tendsto_order.mp ha).2 _ hcut] with t hdt hvt hat
      refine ⟨hdt.neg, ?_⟩
      have hm := mul_le_mul_of_nonneg_right hat.le hvt.le
      have hi : b/k*k = b := div_mul_cancel₀ _ hk.ne'
      nlinarith
    exact hbound.mono fun t ht => neg_lt_neg_iff.mp ht
  · intro u hu
    obtain ⟨k, hlk, hku⟩ := exists_between hu
    have hk : 0 < k := lt_trans (div_pos hb hl) hlk
    have hcut : b/k < l := (div_lt_iff₀ hk).mpr (by
      have h := (div_lt_iff₀ hl).mp hlk
      linarith [mul_comm k l])
    apply linear_upper (a := b/k) (k := k) (div_pos hb hk) hku
    filter_upwards [hd, hv, (tendsto_order.mp ha).1 _ hcut] with t hdt hvt hat
    refine ⟨hdt, ?_⟩
    have hm := mul_le_mul_of_nonneg_right hat.le hvt.le
    have hi : b/k*k = b := div_mul_cancel₀ _ hk.ne'
    nlinarith

/-- Coordinate equations of a supplied forward solution for arbitrary coefficients. -/
def Solution (B : Interaction) (r : State) (x : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (x t i * perCapita B r (x t) i) t

private theorem solution_positive {B r x} (hx : Solution B r x)
    (h₀ : ∀ i, 0 < x 0 i) (i : Fin 6) {t : ℝ} (ht : 0 ≤ t) : 0 < x t i := by
  let g := fun s : ℝ => perCapita B r (x (max 0 s)) i
  have hcont : ContinuousOn x (Ici 0) := fun s hs =>
    (continuousAt_pi.mpr (fun j => (hx s hs j).continuousAt)).continuousWithinAt
  have hc : Continuous (fun s : ℝ => x (max 0 s)) :=
    hcont.comp_continuous (continuous_const.max continuous_id) (fun s => le_max_left 0 s)
  have hg₀ : Continuous (fun z : State => perCapita B r z i) := by
    unfold perCapita
    fun_prop
  have hg : Continuous g := hg₀.comp hc
  let v := fun s : ℝ => Real.exp (-(∫ u in (0 : ℝ)..s, g u))
  have hv (s : ℝ) : HasDerivAt v (-g s * v s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    simpa [v, mul_comm] using hi.neg.exp
  have hp (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun u => x u i * v u) 0 s := by
    convert (hx s hs i).mul (hv s) using 1
    simp [g, max_eq_right hs]
    ring
  have heq := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun u => x u i * v u)
    (fun s hs => (hp s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hp s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hp₀ : 0 < x t i * v t := by simpa [heq, v] using h₀ i
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hp₀

private def input (B : Interaction) (r z : State) (i : Fin 6) : ℝ :=
  r i + ∑ j ∈ Finset.univ.erase i, B i j * z j

private theorem split_growth (B : Interaction) (r z : State) (i : Fin 6) :
    perCapita B r z i = input B r z i + B i i * z i := by
  unfold perCapita input
  rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

/-- All positive forward trajectories converge coordinatewise to the compatible
positive equilibrium when the interaction graph admits a ranking. -/
theorem ranked_convergence {B : Interaction} {r z : State} {rank : Fin 6 → ℕ}
    (hs : RankedSupport B rank) (hn : ∀ i, B i i < 0)
    (hz : ∀ i, 0 < z i) (he : ∀ i, perCapita B r z i = 0)
    {x : ℝ → State} (hx : Solution B r x) (h₀ : ∀ i, 0 < x 0 i) :
    ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (z i)) := by
  suffices h : ∀ n i, rank i = n → Tendsto (fun t => x t i) atTop (𝓝 (z i)) by
    exact fun i => h (rank i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    let b := -B i i
    let a (t : ℝ) := input B r (x t) i
    have hb : 0 < b := neg_pos.mpr (hn i)
    have eqi : input B r z i = b*z i := by
      have e := he i
      rw [split_growth] at e
      dsimp [b]
      linarith
    have ha : Tendsto a atTop (𝓝 (b*z i)) := by
      rw [← eqi]
      apply Tendsto.const_add
      apply tendsto_finsetSum
      intro j hj
      by_cases hB : B i j = 0
      · simp [hB]
      · have hj' := hs i j (Finset.mem_erase.mp hj).1 hB
        exact (ih (rank j) (hi ▸ hj') j rfl).const_mul _
    let v (t : ℝ) := (x t i)⁻¹
    have hp (t : ℝ) (ht : 0 ≤ t) := solution_positive hx h₀ i ht
    have hv : ∀ᶠ t in atTop, 0 < v t :=
      (eventually_ge_atTop 0).mono fun t ht => inv_pos.mpr (hp t ht)
    have hd : ∀ᶠ t in atTop, HasDerivAt v (b-a t*v t) t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      convert (hx t ht i).inv (hp t ht).ne' using 1
      rw [split_growth]
      dsimp [v, b, a]
      field_simp [(hp t ht).ne']
      ring
    have hlim := reciprocal_limit hb (mul_pos hb (hz i)) ha hv hd
    have hlim' := hlim.inv₀ (div_pos hb (mul_pos hb (hz i))).ne'
    simpa [v, hb.ne'] using hlim'

private theorem permanence_of_convergence {B : Interaction} {r z : State}
    (hz : ∀ i, 0 < z i)
    (hc : ∀ x, Solution B r x → (∀ i, 0 < x 0 i) →
      ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (z i))) : Permanent B r := by
  let d := Finset.univ.inf' Finset.univ_nonempty z
  let m := Finset.univ.sup' Finset.univ_nonempty z
  have hd : 0 < d := (Finset.lt_inf'_iff _).mpr fun i _ => hz i
  have hm : 0 < m := lt_of_lt_of_le (hz 0) (Finset.le_sup' z (Finset.mem_univ 0))
  let δ := min d m⁻¹
  have hδ : 0 < δ := lt_min hd (inv_pos.mpr hm)
  refine ⟨δ, hδ, ?_⟩
  intro x h₀ hx i ε hε
  have hlo : δ ≤ z i := (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hup : z i ≤ 1/δ := by
    rw [one_div]
    apply (Finset.le_sup' z (Finset.mem_univ i)).trans
    exact (le_inv_comm₀ hm hδ).mpr (min_le_right _ _)
  have h := tendsto_order.mp (hc x hx h₀ i)
  filter_upwards [h.1 (δ-ε) (by linarith), h.2 (1/δ+ε) (by linarith)] with t hl hu
  exact ⟨hl.le, hu.le⟩

/-- For a sign pattern with negative diagonal, any ranking of its off-diagonal
support certifies qualitative permanence, for every real sign realization. -/
theorem ranked_qualitatively_permanent {A : Interaction} {rank : Fin 6 → ℕ}
    (hs : RankedSupport A rank) (hn : ∀ i, A i i < 0) : QualitativelyPermanent A := by
  intro B hsign r he
  obtain ⟨z, hz, he⟩ := he
  have hsB : RankedSupport B rank := by
    intro i j hij hB
    apply hs i j hij
    rcases lt_or_gt_of_ne hB with h | h
    · exact ((hsign i j).1.mp h).ne
    · exact ((hsign i j).2.mp h).ne'
  apply permanence_of_convergence hz
  intro x hx h₀
  exact ranked_convergence hsB (fun i => (hsign i i).1.mpr (hn i)) hz he hx h₀

end
end Maths.SixSpeciesClassification
