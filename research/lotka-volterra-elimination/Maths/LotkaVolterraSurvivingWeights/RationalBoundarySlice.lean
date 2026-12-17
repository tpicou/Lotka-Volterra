import Maths.LotkaVolterraSurvivingWeights.RationalWeightSolver

/-! Strict invasion on a possibly unbounded, singular equilibrium polyhedron. -/
namespace Maths.LotkaVolterraRelayReduction.RationalConeSearch
variable {n : ℕ}

def Feasible {d : ℕ} (rows : List (Vec d)) (x : Space d) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ a ∈ rows, 0 ≤ form a x

private theorem feasible_add_smul {d : ℕ} {rows : List (Vec d)} {x y : Space d} {c : ℝ}
    (hx : Feasible rows x) (hy : Feasible rows y) (hc : 0 ≤ c) : Feasible rows (x + c • y) := by
  exact ⟨fun i => add_nonneg (hx.1 i) (mul_nonneg hc (hy.1 i)),fun a ha => by
    rw [map_add,map_smul]; exact add_nonneg (hx.2 a ha) (mul_nonneg hc (hy.2 a ha))⟩

/-- Strict positivity on nonempty positive-height slices translates to
strict vertex inequalities and weak recession inequalities. -/
def Slice (rows : List (Vec (n+1))) (f : Space (n+1) →ₗ[ℝ] ℝ) : Prop :=
  ∀ x, Feasible rows x → 0 < x 0 → 0 < f x

private theorem common_gap {α : Type*} (G : List α) (t s : α → ℝ)
    (hw : ∀ g ∈ G, 0 ≤ s g) (hs : ∀ g ∈ G, 0 < t g → 0 < s g) :
    ∃ δ > (0:ℝ), ∀ g ∈ G, δ * t g ≤ s g := by
  induction G with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons g G ih =>
    obtain ⟨d,hd,bound⟩ := ih (fun q h => hw q (by simp [h])) (fun q h => hs q (by simp [h]))
    by_cases ht : 0 < t g
    · let e := min d (s g / t g)
      have he : 0 < e := lt_min hd (div_pos (hs g (by simp) ht) ht)
      refine ⟨e,he,fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (le_div_iff₀ ht).mp (min_le_right _ _)
      · by_cases h : 0 ≤ t q
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h).trans (bound q hq)
        · exact (mul_nonpos_of_nonneg_of_nonpos he.le (le_of_not_ge h)).trans (hw q (by simp [hq]))
    · refine ⟨d,hd,fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (mul_nonpos_of_nonneg_of_nonpos hd.le (le_of_not_gt ht)).trans (hw _ (by simp))
      · exact bound q hq

def live (G : List (Vec (n+1))) := G.any (fun g => decide (0 < g 0))

theorem slice_iff (rows : List (Vec (n+1))) (f : Space (n+1) →ₗ[ℝ] ℝ) :
    Slice rows f ↔ (live (rays (n+1) rows) = true →
      ∀ g ∈ rays (n+1) rows, if 0 < g 0 then 0 < f (cast g) else 0 ≤ f (cast g)) := by
  let G := rays (n+1) rows
  have valid (g) (hg : g ∈ G) : Feasible rows (cast g) := rays_valid rows g hg
  constructor
  · intro slice live' g hg
    obtain ⟨p,hp,hpos⟩ := List.any_eq_true.mp live'
    have positive : 0 < cast p 0 := by unfold cast; exact_mod_cast of_decide_eq_true hpos
    split
    · rename_i h
      exact slice _ (valid g hg) (by unfold cast; exact_mod_cast h)
    · rename_i neg
      have zero : cast g 0 = 0 := le_antisymm (by unfold cast; exact_mod_cast le_of_not_gt neg) ((valid g hg).1 0)
      by_contra! bad
      have sp := slice _ (valid p hp) positive
      let c := f (cast p) / (-f (cast g))
      have hc : 0 ≤ c := (div_pos sp (neg_pos.mpr bad)).le
      have h := slice _ (feasible_add_smul (valid p hp) (valid g hg) hc)
        (by change 0 < cast p 0 + c * cast g 0; simpa [zero] using positive)
      rw [map_add,map_smul] at h
      change 0 < f (cast p) + c * f (cast g) at h
      have cancel : c * (-f (cast g)) = f (cast p) := div_mul_cancel₀ _ (neg_ne_zero.mpr bad.ne)
      linarith
  · intro checks x hx height
    have cover := rays_cover rows x hx.1 hx.2
    have there : live G = true := by
      apply List.any_eq_true.mpr
      by_contra! missing
      have h := cover (-LinearMap.proj (0 : Fin (n+1))) (by
        intro g hg
        change 0 ≤ -(cast g 0)
        have neg : ¬ 0 < g 0 := fun h => missing g hg (decide_eq_true h)
        exact neg_nonneg.mpr (by unfold cast; exact_mod_cast le_of_not_gt neg))
      change 0 ≤ -x 0 at h
      linarith
    have strict (g) (hg : g ∈ G) (h : 0 < cast g 0) : 0 < f (cast g) := by
      have pos : 0 < g 0 := by unfold cast at h; exact_mod_cast h
      simpa [pos] using checks there g hg
    have weak (g) (hg : g ∈ G) : 0 ≤ f (cast g) := by
      by_cases pos : 0 < g 0
      · exact (strict g hg (by unfold cast; exact_mod_cast pos)).le
      · simpa [pos] using checks there g hg
    obtain ⟨δ,hδ,bound⟩ := common_gap G (fun g => cast g 0) (fun g => f (cast g)) weak strict
    have residual := cover (f - δ • LinearMap.proj (0 : Fin (n+1)))
      (fun g hg => sub_nonneg.mpr (bound g hg))
    exact (mul_pos hδ height).trans_le (sub_nonneg.mp residual)

end Maths.LotkaVolterraRelayReduction.RationalConeSearch
