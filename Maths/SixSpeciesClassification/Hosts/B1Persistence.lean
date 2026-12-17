import Maths.SixSpeciesClassification.Hosts.B1LongAverage
import Maths.SixSpeciesClassification.TerminalTrap

namespace B1Localization
open Maths.SixSpeciesClassification Filter Topology Set Function
variable {X : Type*} [TopologicalSpace X]

/-- Compact comparison of two scores with the same positive set on a facet. -/
theorem compact_floor {K : Set X} (hc : IsCompact K) {D V : X → ℝ}
    (hD : Continuous D) (hV : Continuous V)
    (same : ∀ x ∈ K, 0 < D x → 0 < V x) {a : ℝ} (ha : 0 < a) :
    ∃ b > (0:ℝ), ∀ x ∈ K, a ≤ D x → b ≤ V x := by
  obtain ⟨b,hb,bound⟩ := (hc.inter_right (isClosed_le continuous_const hD)).exists_forall_le'
    (f := V) hV.continuousOn (a := 0) (fun x hx => same x hx.1 (ha.trans_le hx.2))
  exact ⟨b,hb,fun x hx h => bound x ⟨hx,h⟩⟩

/-- A multiplier strictly greater than two on the bad set makes the
positive core persist uniformly, including over compact sets of starts. -/
theorem chart_iterates {K : Set X} (hc : IsCompact K)
    (F : X → X) (maps : MapsTo F K K) (V g : X → ℝ) (hV : Continuous V) (hg : Continuous g)
    (vn : ∀ x ∈ K, 0 ≤ V x) (gp : ∀ x ∈ K, 0 < g x)
    (gain : ∀ x ∈ K, V x = 0 → 2 < g x)
    (step : ∀ x ∈ K, g x * V x ≤ V (F x)) :
    ∃ η > (0:ℝ), ∀ n : ℕ, ∀ x ∈ K, min η (2^n * V x) ≤ V (F^[n] x) := by
  obtain ⟨d,hd,near⟩ := TerminalTrap.compact_sublevel hc (isOpen_lt continuous_const hg) hV vn gain
  obtain ⟨b,hb,low⟩ := hc.exists_forall_le' hg.continuousOn (a := 0) gp
  let η := min b 1 * d
  have heta : 0 < η := mul_pos (lt_min hb zero_lt_one) hd
  have next (x) (hx : x ∈ K) : min η (2 * V x) ≤ V (F x) := by
    apply le_trans _ (step x hx)
    by_cases h : V x ≤ d
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (near x hx h).le (vn x hx))
    · apply (min_le_left _ _).trans
      exact (mul_le_mul_of_nonneg_left (le_of_not_ge h) (lt_min hb zero_lt_one).le).trans
        (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (low x hx)) (vn x hx))
  refine ⟨η,heta,?_⟩
  intro n x hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    apply le_trans _ (next _ (maps.iterate n hx))
    apply le_min (min_le_left _ _)
    rw [pow_succ]
    have dbl := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)] at dbl
    apply le_trans _ dbl
    apply le_min
    · exact (min_le_left _ _).trans (by linarith : η ≤ 2*η)
    · exact (min_le_right _ _).trans (by ring_nf; exact le_rfl)

variable {ι : Type*} [Fintype ι] [Nonempty ι]
/-- The facet scores may have different exponents on their intersections.
The common continuous score D gives one boundary neighborhood and one
iteration count valid across the finite cover. -/
theorem boundary_buffers (K : ι → Set X) (compact : ∀ f, IsCompact (K f))
    (F : X → X) (maps : ∀ f, MapsTo F (K f) (K f)) (D : X → ℝ) (hD : Continuous D)
    (V : ι → X → ℝ) (hv : ∀ f, Continuous (V f))
    (same : ∀ f x, x ∈ K f → (0 < V f x ↔ 0 < D x))
    (growth : ∀ f, ∃ η > (0:ℝ), ∀ n : ℕ, ∀ x ∈ K f,
      min η (2^n * V f x) ≤ V f (F^[n] x))
    (a0 : ℝ) (h0 : 0 < a0) :
    ∃ a > (0:ℝ), a < a0 ∧ ∃ b > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ f x, x ∈ K f → a ≤ D x → a < D (F^[n] x) ∧
        ∀ j : ℕ, b ≤ D (F^[j] x) := by
  classical
  choose η pos bound using growth
  choose upper up hu using fun f => compact_floor (compact f) (hv f) hD
    (fun x hx => (same f x hx).mp) (pos f)
  let a := min a0 (Finset.univ.inf' Finset.univ_nonempty upper) / 2
  have abase : 0 < min a0 (Finset.univ.inf' Finset.univ_nonempty upper) :=
    lt_min h0 ((Finset.lt_inf'_iff _).mpr (fun f _ => up f))
  have ha : 0 < a := half_pos abase
  have ltupper (f : ι) : a < upper f := (half_lt_self abase).trans_le
    ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ f)))
  choose start hs hsV using fun f => compact_floor (compact f) hD (hv f)
    (fun x hx => (same f x hx).mpr) ha
  choose lower hl hlD using fun f => compact_floor (compact f) (hv f) hD
    (fun x hx => (same f x hx).mp) (lt_min (pos f) (hs f))
  let b := Finset.univ.inf' Finset.univ_nonempty lower
  refine ⟨a,ha,(half_lt_self abase).trans_le (min_le_left _ _),b,
    (Finset.lt_inf'_iff _).mpr (fun f _ => hl f),?_⟩
  have late (f : ι) : ∀ᶠ n : ℕ in atTop, η f ≤ (2:ℝ)^n * start f := by
    have lim := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const (hs f)
    exact lim.eventually_ge_atTop _
  filter_upwards [Filter.eventually_all.mpr late] with n hn
  intro f x hx hdx
  have floor := hsV f x hx hdx
  constructor
  · apply (ltupper f).trans_le
    apply hu f _ ((maps f).iterate n hx)
    apply le_trans _ (bound f n x hx)
    exact le_min le_rfl ((hn f).trans (mul_le_mul_of_nonneg_left floor (by positivity)))
  · intro j
    apply (Finset.inf'_le _ (Finset.mem_univ f)).trans
    apply hlD f _ ((maps f).iterate j hx)
    apply le_trans _ (bound f j x hx)
    exact min_le_min_left _ (floor.trans (le_mul_of_one_le_left ((hs f).le.trans floor)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))

end B1Localization
