import Maths.SixSpeciesClassification.ProfileACompactFlow
import Maths.SixSpeciesClassification.BoundaryRepulsion

/-! A sufficient criterion reaching the literal original LV permanence
definition. The positive whole-boundary block is an explicit certificate
hypothesis; this file does not derive it from the profile A local exclusion.
In particular no local/Morse component argument is silently replaced by
one global set of weights. -/
namespace Maths.SixSpeciesClassification.ProfileAPermanenceCriterion
open Maths.Counterexample Set Filter Topology
open ProfileACompactFlow
open scoped BoundedContinuousFunction
noncomputable section

/-- Every positive trajectory eventually equals an orbit of this one model. -/
def Absorbs (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) : Prop :=
  ∀ x : ℝ → State, (∀ i, 0 < x 0 i) → Solution B r x →
    ∃ T : ℝ, 0 ≤ T ∧ ∃ z : CompactBoxFlow.Box U,
      (∀ i, 0 < z.val i) ∧ ∀ t ≥ 0, x (T+t) = (model.flow t z).val

def rates (B : Interaction) (r U : State) (i : Fin 6) : CompactBoxFlow.Box U →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => perCapita B r z.val i, by
      dsimp [perCapita]
      apply Continuous.const_add
      apply continuous_finsetSum
      intro j _
      exact ((continuous_apply j).comp continuous_subtype_val).const_mul _⟩

/-- One natural-weight growth block is positive at every boundary start in
the compact actual flow. This is stronger than a collection of local weights. -/
def BoundaryBlock (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) (q : Fin 6 → ℕ) (T : ℝ) : Prop :=
  ∀ z : CompactBoxFlow.Box U, (∃ i, z.val i = 0) →
    0 < ∫ t in (0:ℝ)..T, ∑ i, (q i:ℝ) * perCapita B r (model.flow t z).val i

/-- A whole-boundary block supplies a trajectory-independent lower bound.
The only asymptotic hypothesis is the already constructed absorbing-model
tail; no lower bound is assumed. -/
theorem bounds_of_absorbing_boundary_block (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) (absorbs : Absorbs B r U model)
    (q : Fin 6 → ℕ) (hq : ∀ i, 0 < q i) {T : ℝ} (hT : 0 < T)
    (block : BoundaryBlock B r U model q T) :
    ∃ d > (0:ℝ), ∀ x : ℝ → State, (∀ i, 0 < x 0 i) → Solution B r x →
      ∀ᶠ t : ℝ in atTop, ∀ i, d ≤ x t i ∧ x t i ≤ U i := by
  obtain ⟨η,hη,hproduct⟩ := BoundaryRepulsion.monomial_persistence_of_boundary_block
    model.flow model.continuous model.zero model.add q (populations U) (rates B r U)
    (populations_nonnegative U)
    (by intro i x t ht; exact populations_ode B r U model i x t ht) hT
    (by
      intro z hz
      obtain ⟨i,hi,hzi⟩ := Finset.prod_eq_zero_iff.mp hz
      exact block z ⟨i,eq_zero_of_pow_eq_zero hzi⟩)
  obtain ⟨d,hd,hcoords⟩ := BoundaryRepulsion.coordinates_of_monomial q hq (populations U)
    (populations_nonnegative U) hη
  refine ⟨d,hd,fun x hx hs => ?_⟩
  obtain ⟨entry,hentry,z,hz,hmatch⟩ := absorbs x hx hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hproduct z hz)
  refine eventually_atTop.mpr ⟨entry + max R 0,fun t ht i => ?_⟩
  have hs0 : 0 ≤ t-entry := by linarith [le_max_right R 0]
  have hsR : R ≤ t-entry := by linarith [le_max_left R 0]
  have heq := hmatch (t-entry) hs0
  rw [add_sub_cancel] at heq
  rw [heq]
  exact ⟨hcoords _ (hR _ hsR) i,(model.flow (t-entry) z).property.2 i⟩

/-- The preceding actual-flow bounds imply the exact `Permanent` definition,
including one reciprocal upper bound chosen before the trajectory. -/
theorem permanent_of_absorbing_boundary_block (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) (absorbs : Absorbs B r U model)
    (q : Fin 6 → ℕ) (hq : ∀ i, 0 < q i) {T : ℝ} (hT : 0 < T)
    (block : BoundaryBlock B r U model q T) : Permanent B r := by
  obtain ⟨d,hd,hbounds⟩ := bounds_of_absorbing_boundary_block B r U model absorbs q hq hT block
  let M := max 1 (Finset.univ.sup' Finset.univ_nonempty U)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hUM (i : Fin 6) : U i ≤ M :=
    (Finset.le_sup' U (Finset.mem_univ i)).trans (le_max_right _ _)
  let δ := min d (1/M)
  have hδ : 0 < δ := lt_min hd (div_pos zero_lt_one hM)
  have hδd : δ ≤ d := min_le_left _ _
  have hδM : δ*M ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right d (1/M)) hM.le
    simpa only [div_mul_cancel₀ _ hM.ne'] using h
  have hupper : M ≤ 1/δ := (le_div_iff₀ hδ).mpr (by nlinarith)
  refine ⟨δ,hδ,fun x hx hs i ε hε => ?_⟩
  filter_upwards [hbounds x hx hs] with t ht
  constructor
  · linarith [(ht i).1]
  · exact ((ht i).2.trans ((hUM i).trans hupper)).trans (by linarith)

/-- For profile A the absorbing flow is constructed. It remains sufficient
to supply a common natural-weight positive boundary block on each candidate
positive box/model; this theorem does not assert that such a block exists. -/
theorem profile_a_permanent_of_boundary_blocks (B : Interaction) (r : State)
    (hB : ProfileARealization.RealizesCanonical B)
    (certificate : ∀ U : State, (∀ i, 0 < U i) →
      ∀ model : CompactBoxFlow.Model (vectorField B r) U,
        ∃ q : Fin 6 → ℕ, (∀ i, 0 < q i) ∧
          ∃ T > (0:ℝ), BoundaryBlock B r U model q T) : Permanent B r := by
  obtain ⟨U,hU,model,absorbs⟩ := exists_absorbing_model B r hB
  obtain ⟨q,hq,T,hT,block⟩ := certificate U hU model
  exact permanent_of_absorbing_boundary_block B r U model absorbs q hq hT block

end
end Maths.SixSpeciesClassification.ProfileAPermanenceCriterion
