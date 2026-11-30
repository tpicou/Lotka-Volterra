import Maths.SixSpeciesClassification.ActualCorrectedProduct

/-! Actual outsider isolation for complete bounded LV trajectories near
a resident face. The resident floor and box bounds define a compact tube;
no invariant tube or inverse flow is assumed. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.ProfileAResidentIsolation
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  CorrectedGrowth ActualCorrectedProduct
noncomputable section

private theorem rate_sum_of_principal (B : Interaction) (r : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) (i : Fin 6) (x : State) :
    correctedRate B r I i x = formalRate B r I i +
      ∑ k ∈ Finset.univ \ I, correctedCoefficient B I i k * x k := by
  simpa only [coefficient_eq_column] using corrected_rate_of_principal B r hB I i x

private theorem rate_sum (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (I : Face) (i : Fin 6) (x : State) :
    correctedRate B r I i x = formalRate B r I i +
      ∑ k ∈ Finset.univ \ I, correctedCoefficient B I i k * x k :=
  rate_sum_of_principal B r (ProfileAPrincipalMinors.original_principal_positive B hB) I i x

/-- One uniform outsider cap preserves every nonzero formal invasion sign. -/
theorem exists_sign_cap (B : Interaction) (r : State) (hB : RealizesCanonical B)
    (I : Face) :
    ∃ ε > (0:ℝ), ∀ x : State,
      (∀ k, k ∉ I → 0 ≤ x k ∧ x k ≤ ε) → ∀ i,
      (0 < formalRate B r I i → 0 < correctedRate B r I i x) ∧
      (formalRate B r I i < 0 → correctedRate B r I i x < 0) := by
  classical
  let C := fun i => ∑ k ∈ Finset.univ \ I, |correctedCoefficient B I i k|
  have hC (i : Fin 6) : 0 ≤ C i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let e := fun i => if formalRate B r I i = 0 then (1:ℝ)
    else |formalRate B r I i| / (2*(C i+1))
  have he (i : Fin 6) : 0 < e i := by
    dsimp [e]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.mpr h) (by have := hC i; positivity)
  let ε := Finset.univ.inf' Finset.univ_nonempty e
  have hε : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => he i)
  refine ⟨ε,hε,fun x hx i => ?_⟩
  let E := ∑ k ∈ Finset.univ \ I, correctedCoefficient B I i k * x k
  have bound : |E| ≤ C i * ε := by
    calc
      |E| ≤ ∑ k ∈ Finset.univ \ I, |correctedCoefficient B I i k * x k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ \ I, |correctedCoefficient B I i k| * ε := by
        apply Finset.sum_le_sum
        intro k hk
        have hkI := (Finset.mem_sdiff.mp hk).2
        rw [abs_mul, abs_of_nonneg (hx k hkI).1]
        exact mul_le_mul_of_nonneg_left (hx k hkI).2 (abs_nonneg _)
      _ = C i * ε := (Finset.sum_mul _ _ _).symm
  have small (hne : formalRate B r I i ≠ 0) : |E| < |formalRate B r I i| := by
    have hl : ε ≤ e i := Finset.inf'_le e (Finset.mem_univ i)
    have hpden : 0 < 2*(C i+1) := by have := hC i; positivity
    simp only [e, ite_eq_right hne] at hl
    have hmul := (le_div_iff₀ hpden).mp hl
    have hprod := mul_nonneg (hC i) hε.le
    have strict : C i * ε < |formalRate B r I i| := by nlinarith
    exact bound.trans_lt strict
  have rate : correctedRate B r I i x = formalRate B r I i + E := rate_sum B r hB I i x
  constructor
  · intro hpos
    have h := abs_lt.mp (small hpos.ne')
    rw [abs_of_pos hpos] at h
    linarith
  · intro hneg
    have h := abs_lt.mp (small hneg.ne)
    rw [abs_of_neg hneg] at h
    linarith

private theorem rate_restrict_of_principal (B : Interaction) (r : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I U : Face) (hIU : Disjoint I U) (i : Fin 6) (x : State)
    (zeroRate : formalRate B r I i = 0)
    (outside : ∀ k, k ∉ I → k ∉ U → x k = 0) :
    correctedRate B r I i x = ∑ k : U, correctedCoefficient B I i k * x k := by
  rw [rate_sum_of_principal B r hB I i x, zeroRate, zero_add,
    Finset.sum_coe_sort U (fun k => correctedCoefficient B I i k * x k)]
  symm
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ k,
      fun hi => Finset.disjoint_left.mp hIU hi hk⟩
  · intro k hk hkU
    rw [outside k (Finset.mem_sdiff.mp hk).2 hkU, mul_zero]

private theorem weighted_rate_restrict_of_principal (B : Interaction) (r : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (I U : Face) (hIU : Disjoint I U)
    (p : U → ℝ) (x : State) (zeroRate : ∀ i : U, formalRate B r I i = 0)
    (outside : ∀ k, k ∉ I → k ∉ U → x k = 0) :
    (∑ i : U, p i * correctedRate B r I i x) =
      ∑ k : U, (∑ i : U, p i * correctedCoefficient B I i k) * x k := by
  simp_rw [rate_restrict_of_principal B r hB I U hIU _ x (zeroRate _) outside]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Sign-preserving compact resident tubes contain no complete trajectory
with an outsider. This derives coordinate support preservation from the LV
equations and uses the actual continuous corrected product at its boundary. -/
theorem compact_isolation_of_principal {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (B : Interaction) (r : State) (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (I : Face)
    (v : X → State) (hv : Continuous v) (nonnegative : ∀ z i, 0 ≤ v z i)
    (residents : ∀ z j, j ∈ I → 0 < v z j)
    (signs : ∀ z i,
      (0 < formalRate B r I i → 0 < correctedRate B r I i (v z)) ∧
      (formalRate B r I i < 0 → correctedRate B r I i (v z) < 0))
    (path : ℝ → X) (ode : CompleteLV B r (v ∘ path)) :
    ∀ t k, k ∉ I → v (path t) k = 0 := by
  classical
  have nonzeroRate (i : Fin 6) (hi : formalRate B r I i ≠ 0) : v (path 0) i = 0 := by
    by_contra hzero
    have initial : 0 < v (path 0) i := lt_of_le_of_ne (nonnegative _ i) (Ne.symm hzero)
    let V := fun z => population B I i (v z)
    let g := fun z => correctedRate B r I i (v z)
    have hV : Continuous V := continuous_population B I i v hv residents
    have hg : Continuous g := by
      dsimp [g,correctedRate,growth]
      fun_prop
    have positive : ∀ t, 0 < V (path t) := fun t => population_positive B I i _
      (coordinate_positive B r (v ∘ path) ode (fun t j => nonnegative (path t) j) i initial t)
    have derivative : ∀ t, HasDerivAt (fun s => V (path s))
        (V (path t) * g (path t)) t := fun t =>
      population_derivative B r I (v ∘ path) ode (fun t j hj => residents (path t) j hj) i t
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · exact CompactStrictDecay.no_complete_positive_path V g hV hg
        (fun z _ => (signs z i).2 hneg) path positive derivative
    · exact no_complete_positive_path_of_positive_rate V g hV hg
        (fun z _ => (signs z i).1 hpos) path positive derivative
  let U := Finset.univ.filter (fun i => i ∉ I ∧ 0 < v (path 0) i)
  have memU (i : Fin 6) : i ∈ U ↔ i ∉ I ∧ 0 < v (path 0) i := by simp [U]
  have disjoint : Disjoint I U := Finset.disjoint_left.mpr (fun i hi hU => (memU i).mp hU |>.1 hi)
  have zeroRate (i : U) : formalRate B r I i = 0 := by
    by_contra hn
    exact ((memU i).mp i.property).2.ne' (nonzeroRate i hn)
  have active (i : U) (t : ℝ) : 0 < v (path t) i :=
    coordinate_positive B r (v ∘ path) ode (fun t j => nonnegative (path t) j) i
      ((memU i).mp i.property).2 t
  have outside (t : ℝ) (i : Fin 6) (hi : i ∉ I) (hU : i ∉ U) : v (path t) i = 0 := by
    have hn : ¬ 0 < v (path 0) i := fun h => hU ((memU i).mpr ⟨hi,h⟩)
    have hz : v (path 0) i = 0 := le_antisymm (le_of_not_gt hn) (nonnegative _ i)
    exact (coordinate_zero_iff B r (v ∘ path) ode i t 0).mpr hz
  intro t k hk
  by_contra hzero
  have hk0 : v (path 0) k ≠ 0 := fun h => hzero
    ((coordinate_zero_iff B r (v ∘ path) ode k t 0).mpr h)
  have hkU : k ∈ U := (memU k).mpr ⟨hk,lt_of_le_of_ne (nonnegative _ k) (Ne.symm hk0)⟩
  let k0 : U := ⟨k,hkU⟩
  obtain ⟨p,hp,negative⟩ := OutsiderWeights.exists_negative_outsider_weights_of_principal B hB I U disjoint
  let σ := fun k : U => ∑ i : U, p i * correctedCoefficient B I i k
  have hσ (j : U) : σ j < 0 := by
    simpa only [σ,coefficient_eq_column] using negative j
  let Y := {z : X // ∀ j, j ∉ I → j ∉ U → v z j = 0}
  have closed : IsClosed {z : X | ∀ j, j ∉ I → j ∉ U → v z j = 0} := by
    have h : IsClosed (⋂ j : Fin 6, ⋂ (_ : j ∉ I), ⋂ (_ : j ∉ U),
        {z : X | v z j = 0}) :=
      isClosed_iInter (fun j : Fin 6 => isClosed_iInter (fun _ : j ∉ I =>
      isClosed_iInter (fun _ : j ∉ U =>
        isClosed_eq ((continuous_apply j).comp hv)
          (continuous_const : Continuous (fun _ : X => (0:ℝ))))))
    simpa only [Set.iInter_ofPred] using h
  let : CompactSpace Y := isCompact_iff_compactSpace.mp closed.isCompact
  let f := fun (i : U) (z : Y) => population B I i (v z.val)
  let W := fun z : Y => product p (fun i => f i z)
  let G := fun z : Y => ∑ j : U, σ j * v z.val j
  have hf (i : U) : Continuous (f i) :=
    (continuous_population B I i v hv residents).comp continuous_subtype_val
  have hW : Continuous W := continuous_product p hp f hf
  have hG : Continuous G := by
    have hvY : Continuous (fun z : Y => v z.val) := hv.comp continuous_subtype_val
    exact continuous_finsetSum _ (fun j _ =>
      continuous_const.mul ((continuous_apply (j : Fin 6)).comp hvY))
  have strict (z : Y) (hz : 0 < W z) : G z < 0 := by
    have hkpos : 0 < v z.val k0 := by
      apply lt_of_le_of_ne (nonnegative z.val k0)
      intro he
      have hfzero : f k0 z = 0 := (population_zero_iff B I k0 _).mpr he.symm
      have hwzero : W z = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ k0)
        change (f k0 z) ^ p k0 = 0
        rw [hfzero,Real.zero_rpow (hp k0).ne']
      exact hz.ne' hwzero
    exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hσ j).le (nonnegative z.val j))
      ⟨k0,Finset.mem_univ k0,mul_neg_of_neg_of_pos (hσ k0) hkpos⟩
  let curve : ℝ → Y := fun s => ⟨path s,outside s⟩
  have positive : ∀ s, 0 < W (curve s) := by
    intro s
    exact Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos
      (population_positive B I i _ (active i s)) _)
  have derivative (s : ℝ) : HasDerivAt (fun u => W (curve u))
      (W (curve s) * G (curve s)) s := by
    have h := product_derivative p (fun i u => f i (curve u))
      (fun i u => correctedRate B r I i (v (path u)))
      (fun i u => population_positive B I i _ (active i u))
      (fun i u => population_derivative B r I (v ∘ path) ode
        (fun u j hj => residents (path u) j hj) i u) s
    have rate := weighted_rate_restrict_of_principal B r hB I U disjoint p (v (path s)) zeroRate (outside s)
    simpa only [W,G,σ,curve,rate] using h
  exact CompactStrictDecay.no_complete_positive_path W G hW hG strict curve positive derivative

theorem compact_isolation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (B : Interaction) (r : State) (hB : RealizesCanonical B) (I : Face)
    (v : X → State) (hv : Continuous v) (nonnegative : ∀ z i, 0 ≤ v z i)
    (residents : ∀ z j, j ∈ I → 0 < v z j)
    (signs : ∀ z i,
      (0 < formalRate B r I i → 0 < correctedRate B r I i (v z)) ∧
      (formalRate B r I i < 0 → correctedRate B r I i (v z) < 0))
    (path : ℝ → X) (ode : CompleteLV B r (v ∘ path)) :
    ∀ t k, k ∉ I → v (path t) k = 0 :=
  compact_isolation_of_principal (X := X) B r (ProfileAPrincipalMinors.original_principal_positive B hB) I
    v hv nonnegative residents signs path ode

/-- Uniformly positive residents in a bounded actual LV complete trajectory
cannot coexist with outsiders that remain uniformly small for all real
times. The cap depends only on the original matrix, growth vector, and face;
the resident floor and box may be chosen afterward. -/
theorem exists_isolating_tube (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (I : Face) :
    ∃ ε > (0:ℝ), ∀ d : ℝ, 0 < d → ∀ upper : State, ∀ x : ℝ → State,
      CompleteLV B r x →
      (∀ t i, 0 ≤ x t i ∧ x t i ≤ upper i) →
      (∀ t j, j ∈ I → d ≤ x t j) →
      (∀ t k, k ∉ I → x t k ≤ ε) →
      ∀ t k, k ∉ I → x t k = 0 := by
  classical
  obtain ⟨ε,hε,sign_cap⟩ := exists_sign_cap B r hB I
  refine ⟨ε,hε,fun d hd upper x ode bounded floor cap => ?_⟩
  let low : State := fun i => if i ∈ I then d else 0
  let high : State := fun i => if i ∈ I then upper i else min (upper i) ε
  let X := {z : State // z ∈ Icc low high}
  let : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  have membership (t : ℝ) : x t ∈ Icc low high := by
    constructor
    · intro i
      by_cases hi : i ∈ I
      · simpa [low,hi] using floor t i hi
      · simpa [low,hi] using (bounded t i).1
    · intro i
      by_cases hi : i ∈ I
      · simpa [high,hi] using (bounded t i).2
      · simpa [high,hi] using le_min (bounded t i).2 (cap t i hi)
  have hn (z : X) (i : Fin 6) : 0 ≤ z.val i := by
    have h := z.property.1 i
    by_cases hi : i ∈ I
    · have hz : d ≤ z.val i := by simpa [low,hi] using h
      exact hd.le.trans hz
    · simpa [low,hi] using h
  have hr (z : X) (j : Fin 6) (hj : j ∈ I) : 0 < z.val j := by
    have h : d ≤ z.val j := by simpa [low,hj] using z.property.1 j
    exact hd.trans_le h
  have hc (z : X) (k : Fin 6) (hk : k ∉ I) : z.val k ≤ ε := by
    have h : z.val k ≤ min (upper k) ε := by simpa [high,hk] using z.property.2 k
    exact h.trans (min_le_right _ _)
  exact compact_isolation B r hB I (fun z : X => z.val) continuous_subtype_val hn hr
    (fun z => sign_cap z.val (fun k hk => ⟨hn z k,hc z k hk⟩))
    (fun t => ⟨x t,membership t⟩) ode

end
end Maths.SixSpeciesClassification.ProfileAResidentIsolation
