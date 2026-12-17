import Maths.SixSpeciesClassification.Hosts.B1Means

/-! Scores for the six facets, and repulsion on the portions without a terminal support. -/
namespace B1Localization
open Maths.Counterexample Maths.SixSpeciesClassification
open B1Realization ResidentMeanBridge ProfileACompactFlow
open Filter Topology Set MeasureTheory Function
open scoped BoundedContinuousFunction
noncomputable section
abbrev Box (U : State) := CompactBoxFlow.Box U
abbrev Flow (U : State) := CompactBoxFlow.Model (vectorField A r) U

def monomial {U : State} (p : Species → ℕ) (x : Box U) : ℝ := ∏ i, x.val i ^ p i
theorem monomial_cont {U : State} (p : Species → ℕ) : Continuous (monomial (U:=U) p) :=
  continuous_finsetProd _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).pow _
theorem monomial_nn {U : State} (p : Species → ℕ) (x : Box U) : 0 ≤ monomial p x :=
  Finset.prod_nonneg fun i _ => pow_nonneg (x.property.1 i) _
theorem supp_mem {U : State} (x : Box U) (i : Species) : i ∈ supp U x ↔ 0 < x.val i :=
  PopulationSupport.mem_support _ _ _
theorem monomial_pos {U : State} (p : Species → ℕ) (x : Box U) :
    0 < monomial p x ↔ ∀ i, 0 < p i → i ∈ supp U x := by
  constructor
  · intro h i hi
    rw [supp_mem]
    by_contra! low
    have zero := le_antisymm low (x.property.1 i)
    have vanish : monomial p x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero,hi.ne'])
    linarith
  · intro h
    apply Finset.prod_pos
    intro i _
    by_cases zero : p i = 0
    · simp [zero]
    · exact pow_pos ((supp_mem x i).mp (h i (Nat.pos_of_ne_zero zero))) _

def indicator (s : Mask) (i : Species) : ℕ := if i ∈ members s then 1 else 0
def score {U : State} (x : Box U) : ℝ := ∑ k, monomial (indicator (node k)) x
def localScore {U : State} (f : Species) (x : Box U) : ℝ := ∑ b, monomial (powers f b) x
theorem score_cont {U : State} : Continuous (score (U:=U)) :=
  continuous_finsetSum _ fun k _ => monomial_cont (indicator (node k))
theorem local_cont {U : State} (f : Species) : Continuous (localScore (U:=U) f) :=
  continuous_finsetSum _ fun b _ => monomial_cont (powers f b)
theorem score_nn {U : State} (x : Box U) : 0 ≤ score x := Finset.sum_nonneg fun _ _ => monomial_nn _ _
theorem local_nn {U : State} (f : Species) (x : Box U) : 0 ≤ localScore f x :=
  Finset.sum_nonneg fun _ _ => monomial_nn _ _
theorem score_pos {U : State} (x : Box U) : 0 < score x ↔ Rich (supp U x) := by
  rw [score, Finset.sum_pos_iff_of_nonneg (fun k _ => monomial_nn _ _)]
  simp only [Finset.mem_univ,true_and,monomial_pos,indicator]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,fun i hi => h i (by simp [hi])⟩
  · rintro ⟨k,h⟩
    refine ⟨k,fun i hi => h ?_⟩
    by_contra miss
    simp [miss] at hi
theorem local_pos {U : State} (f : Species) (x : Box U) (zero : x.val f = 0) :
    0 < localScore f x ↔ 0 < score x := by
  obtain ⟨s,hs⟩ := members_surjective (supp U x)
  have miss : f ∉ members s := by rw [hs,supp_mem,zero]; simp
  rw [score_pos,← hs,(arithmetic.2.1 f s miss),localScore,
    Finset.sum_pos_iff_of_nonneg (fun b _ => monomial_nn _ _)]
  simp only [Finset.mem_univ,true_and,monomial_pos,arithmetic.1,hs]
  rfl

theorem monomial_flow {U : State} (m : Flow U) (p : Species → ℕ) (T : ℝ) (ht : 0 ≤ T) (x : Box U) :
    monomial p (m.flow T x) = monomial p x * Real.exp (∫ t in (0:ℝ)..T, observable U p (m.flow t x)) := by
  have path : Continuous (fun t => m.flow t x) := m.continuous.comp (continuous_id.prodMk continuous_const)
  have h := TerminalTrap.monomial_evolution p (fun i t => populations U i (m.flow t x))
    (fun i t => rateFunction A r (populations U) i (m.flow t x))
    (fun i => (populations U i).continuous.comp path)
    (fun i => (rateFunction A r (populations U) i).continuous.comp path) ht
    (fun i t h => populations_ode A r U m i x t h.1)
  simpa only [m.zero,observable_apply,rateFunction_apply,monomial,populations,
    BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk] using h

theorem supp_flow {U : State} (m : Flow U) {t : ℝ} (ht : 0 ≤ t) (x : Box U) :
    supp U (m.flow t x) = supp U x := by
  ext i
  rw [supp_mem,supp_mem]
  have h := monomial_flow m (fun j => if j = i then 1 else 0) t ht x
  simp [monomial,Finset.prod_ite_eq'] at h
  rw [h,mul_pos_iff_of_pos_right (Real.exp_pos _)]

def facet (U : State) (f : Species) := {x : Box U | x.val f = 0}
theorem compact_facet (U : State) (f : Species) : IsCompact (facet U f) :=
  (isClosed_eq ((continuous_apply f).comp continuous_subtype_val) continuous_const).isCompact
theorem maps_facet {U : State} (m : Flow U) {t : ℝ} (ht : 0 ≤ t) (f : Species) :
    MapsTo (m.flow t) (facet U f) (facet U f) := by
  intro x hx
  change (m.flow t x).val f = 0
  apply le_antisymm _ ((m.flow t x).property.1 f)
  apply le_of_not_gt
  change ¬ 0 < (m.flow t x).val f
  rw [← supp_mem,supp_flow m ht,supp_mem]
  exact (show x.val f = 0 from hx).not_gt

theorem local_blocks {U : State} (m : Flow U) (f : Species) (b : Fin 2) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ facet U f, score x = 0 →
       T/2 < ∫ t in (0:ℝ)..T, observable U (powers f b) (m.flow t x) := by
  let marker : Box U →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => x.val f + score x, ((continuous_apply f).comp continuous_subtype_val).add score_cont⟩
  have h := long_average m.flow m.continuous m.add marker (observable U (powers f b))
    (fun x => add_nonneg (x.property.1 f) (score_nn x)) (1/2) (by
      intro μ inv hz
      apply lt_of_lt_of_le (by norm_num : (1/2:ℝ)<1)
      apply facet_mean m μ inv f b
      filter_upwards [hz] with x h
      change x.val f + score x = 0 at h
      have a : 0 ≤ x.val f := x.property.1 f
      have d := score_nn x
      constructor
      · rw [supp_mem]; linarith
      · rw [← score_pos]; linarith)
  filter_upwards [h] with T hT
  intro x hx hd
  rw [show T/2 = (1/2:ℝ)*T by ring]
  apply hT x
  intro t ht
  change (m.flow t x).val f + score (m.flow t x) = 0
  have z : (m.flow t x).val f = 0 := maps_facet m ht.1 f hx
  rw [z,zero_add]
  apply le_antisymm _ (score_nn _)
  apply le_of_not_gt
  rw [score_pos,supp_flow m ht.1,← score_pos,hd]
  exact lt_irrefl _

end
end B1Localization
