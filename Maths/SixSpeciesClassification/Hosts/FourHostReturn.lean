import Maths.SixSpeciesClassification.Hosts.FourHostData
import Maths.SixSpeciesClassification.Hosts.SupportChartReturn

/-! Specialization of the support-chart return theorem to the original F2 and F1 data. -/
namespace FourHosts
open Maths.Counterexample Maths.SixSpeciesClassification
open ResidentMeanBridge InvariantPhysicalMeans ProfileACompactFlow
open Filter Topology Set MeasureTheory Function
open scoped BoundedContinuousFunction
noncomputable section

def layout : SupportCharts.Layout 3 3 := ⟨slow,node⟩

def witness (F : Family) : SupportCharts.Witness layout where
  A := A F
  r := r F
  w := w F
  powers := powers F
  face := face F
  rank := rank F
  ranked := by
    have check : ∀ i j : Species, j ≠ i → 0 < interaction F i j → rank F j < rank F i := by
      cases F <;> decide +kernel
    intro i j h p
    unfold A at p
    exact check i j h (by exact_mod_cast p)
  diagonal := by
    have h : ∀ i, interaction F i i < 0 := by cases F <;> decide +kernel
    intro i
    unfold A
    exact_mod_cast h i
  weights := by cases F <;> decide +kernel
  start := by decide +kernel
  chart := by
    intro f s miss
    change Rich (members s) ↔ ∃ b, ∀ i, 0 < powers F f b i → i ∈ members s
    rw [(arithmetic F).2.1 f s miss]
    simp only [(arithmetic F).1]
    rfl
  uniqueFace := physical_face F
  expansion := by
    intro f b s miss feasible poor
    have valid : Feasible F s := fun i hi => Rat.cast_pos.mp (feasible i hi)
    change 1 ≤ ∑ i, (powers F f b i : ℝ) * perCapita (A F) (r F) (face F s) i
    simp_rw [face_rates]
    exact_mod_cast (arithmetic F).2.2.2 f b s miss valid poor
  contraction := by
    intro s feasible proper rich
    have valid : Feasible F s := fun i hi => Rat.cast_pos.mp (feasible i hi)
    obtain ⟨j,rfl⟩ := (arithmetic F).2.2.1 s valid proper rich
    change (∑ i, (w F i : ℝ) * perCapita (A F) (r F) (face F (node j)) i) ≤ -1
    simp_rw [face_rates]
    exact_mod_cast (face_checks F).2.2.2 j

variable (F : Family)
def observable (U : State) (p : Species → ℕ) : CompactBoxFlow.Box U →ᵇ ℝ :=
  SupportCharts.observable (witness F) U p

theorem observable_apply (U : State) (p : Species → ℕ) (x : CompactBoxFlow.Box U) :
    observable F U p x = ∑ i, (p i : ℝ) * affineGrowth (A F) (r F) x.val i :=
  SupportCharts.observable_apply (witness F) U p x

def supp (U : State) (z : CompactBoxFlow.Box U) :=
  SupportCharts.supp U z

theorem mean_lower {U : State} (model : CompactBoxFlow.Model (vectorField (A F) (r F)) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (H : Finset Species → Prop) (aeH : ∀ᵐ z ∂(μ : Measure _), H (supp U z))
    (p : Species → ℕ) (c : ℝ) (sign : ℝ)
    (bound : ∀ s : Mask, H (members s) → Feasible F s →
      c ≤ sign * ∑ i, (p i : ℝ) * affineGrowth (A F) (r F) (face F s) i) :
    c ≤ sign * ∫ z, observable F U p z ∂(μ : Measure _) :=
  SupportCharts.mean_lower (witness F) model μ inv H aeH p c sign (fun s hs feasible =>
    bound s hs (fun i hi => Rat.cast_pos.mp (feasible i hi)))

theorem facet_mean {U : State} (model : CompactBoxFlow.Model (vectorField (A F) (r F)) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ) (f : Facet) (b : Fin 2)
    (support : ∀ᵐ z ∂(μ : Measure _), slow f ∉ supp U z ∧ ¬ Rich (supp U z)) :
    1 ≤ ∫ z, observable F U (powers F f b) z ∂(μ : Measure _) :=
  SupportCharts.facet_mean (witness F) model μ inv f b support

theorem terminal_mean {U : State} (model : CompactBoxFlow.Model (vectorField (A F) (r F)) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (support : ∀ᵐ z ∂(μ : Measure _), supp U z ≠ Finset.univ ∧ Rich (supp U z)) :
    (∫ z, observable F U (w F) z ∂(μ : Measure _)) ≤ -(1:ℝ) :=
  SupportCharts.terminal_mean (witness F) model μ inv support

abbrev Box (U : State) :=
  SupportCharts.Box U

abbrev Flow (U : State) :=
  SupportCharts.Flow (witness F) U

def monomial {U : State} (p : Species → ℕ) (x : Box U) : ℝ :=
  SupportCharts.monomial p x

theorem monomial_cont {U : State} (p : Species → ℕ) : Continuous (monomial (U:=U) p) :=
  SupportCharts.monomial_cont p

theorem monomial_nn {U : State} (p : Species → ℕ) (x : Box U) : 0 ≤ monomial p x :=
  SupportCharts.monomial_nn p x

theorem supp_mem {U : State} (x : Box U) (i : Species) : i ∈ supp U x ↔ 0 < x.val i :=
  SupportCharts.supp_mem x i

theorem monomial_pos {U : State} (p : Species → ℕ) (x : Box U) :
    0 < monomial p x ↔ ∀ i, 0 < p i → i ∈ supp U x :=
  SupportCharts.monomial_pos p x

def indicator (s : Mask) (i : Species) : ℕ :=
  SupportCharts.indicator s i

def score {U : State} (x : Box U) : ℝ :=
  SupportCharts.score (L:=layout) x

def localScore {U : State} (f : Facet) (x : Box U) : ℝ :=
  SupportCharts.localScore (witness F) f x

theorem score_cont {U : State} : Continuous (score (U:=U)) :=
  SupportCharts.score_cont (L:=layout)

theorem local_cont {U : State} (f : Facet) : Continuous (localScore F (U:=U) f) :=
  SupportCharts.local_cont (witness F) f

theorem score_nn {U : State} (x : Box U) : 0 ≤ score x :=
  SupportCharts.score_nn (L:=layout) x

theorem local_nn {U : State} (f : Facet) (x : Box U) : 0 ≤ localScore F f x :=
  SupportCharts.local_nn (witness F) f x

theorem score_pos {U : State} (x : Box U) : 0 < score x ↔ Rich (supp U x) :=
  SupportCharts.score_pos (L:=layout) x

theorem local_pos {U : State} (f : Facet) (x : Box U) (zero : x.val (slow f) = 0) :
    0 < localScore F f x ↔ 0 < score x :=
  SupportCharts.local_pos (witness F) f x zero

theorem monomial_flow {U : State} (m : Flow F U) (p : Species → ℕ) (T : ℝ) (ht : 0 ≤ T) (x : Box U) :
    monomial p (m.flow T x) = monomial p x * Real.exp (∫ t in (0:ℝ)..T, observable F U p (m.flow t x)) :=
  SupportCharts.monomial_flow (witness F) m p T ht x

theorem supp_flow {U : State} (m : Flow F U) {t : ℝ} (ht : 0 ≤ t) (x : Box U) :
    supp U (m.flow t x) = supp U x :=
  SupportCharts.supp_flow (witness F) m ht x

def facet (U : State) (f : Facet) :=
  SupportCharts.facet (L:=layout) U f

theorem compact_facet (U : State) (f : Facet) : IsCompact (facet U f) :=
  SupportCharts.compact_facet (L:=layout) U f

theorem maps_facet {U : State} (m : Flow F U) {t : ℝ} (ht : 0 ≤ t) (f : Facet) :
    MapsTo (m.flow t) (facet U f) (facet U f) :=
  SupportCharts.maps_facet (witness F) m ht f

theorem local_blocks {U : State} (m : Flow F U) (f : Facet) (b : Fin 2) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ facet U f, score x = 0 →
       T/2 < ∫ t in (0:ℝ)..T, observable F U (powers F f b) (m.flow t x) :=
  SupportCharts.local_blocks (witness F) m f b

theorem boundary_return {U : State} (m : Flow F U) (a0 : ℝ) (h0 : 0 < a0) :
    ∃ a > (0:ℝ), a < a0 ∧ ∃ T > (0:ℝ), ∀ f x, x ∈ facet U f → a ≤ score x →
      a < score (m.flow T x) ∧
      (∫ t in (0:ℝ)..T, observable F U (w F) (m.flow t x)) < -(1/2:ℝ)*T :=
  SupportCharts.boundary_return (witness F) m a0 h0

theorem actual_box :
    ∃ U : State, (∀ i, 1 ≤ U i) ∧ (∀ x ∈ Icc 0 U, ∀ i, x i = U i → perCapita (A F) (r F) x i < 0) ∧
      Nonempty (Flow F U) :=
  SupportCharts.actual_box (witness F)

theorem strict_strip {U : State} (hu : ∀ i, 1 ≤ U i) (m : Flow F U) :
    ∃ (L : Set (Box U)) (T : ℝ), IsCompact L ∧ 0 < T ∧
      (∃ y ∈ L, ∀ i, 0 < y.val i) ∧ ∀ y ∈ L,
      m.flow T y ∈ _root_.interior L ∧
        (∫ t in (0:ℝ)..T, observable F U (w F) (m.flow t y)) < -(1/2:ℝ)*T :=
  SupportCharts.strict_strip (witness F) hu m

end
end FourHosts
