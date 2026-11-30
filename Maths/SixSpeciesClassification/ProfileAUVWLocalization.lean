import Maths.SixSpeciesClassification.ProfileAUVWBoundary
import Maths.SixSpeciesClassification.ProfileAUVWSignEquation
import Mathlib.Dynamics.Ergodic.Conservative

/-! Localization of positive support-cell mass to recurrent points of the
sampled set and to the unique formal face in the original coordinates. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWLocalization
open Set Filter Function MeasureTheory Topology
open Maths.Counterexample ProfileACompactFlow ProfileAFormalFaces
open ProfileAUVWBoundary ProfileAUVWRealization ProfileAUVWMixtures
noncomputable section

/-- Normalization and permutation carry every formal equilibrium to its
displayed formal equilibrium, including faces with zero boundary mass. -/
theorem normalized_formal {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) (s : Mask) :
    let p := extract (normalizedDisplay k B q)
    PositiveEquilibriumNormalization.coordinates q (formalFace B r (cell k s)) ∘ permutation k =
      formalFace (ProfileAUVWExclusion.matrix p) (ProfileAUVWExclusion.intrinsic p)
        (ProfileARowCertificates.maskFace s.val) := by
  intro p
  let S := ProfileARowCertificates.maskFace s.val
  have mem_iff (i : Fin 6) : i ∈ S ↔ resident s i = true := by
    simp [S,ProfileARowCertificates.maskFace,ProfileACanonical.present,resident]
  have hp := (normalized_representation hB q hq).1
  apply formalFace_unique_of_det_ne_zero _ _ _
    (PrincipalRestriction.det_finset_pos _ (ProfileAUVWPrincipal.displayed_principal p hp) S).ne'
  · intro i hi
    apply (PositiveEquilibriumNormalization.coordinates_zero_iff _ _ hq _).mpr
    apply formalFace_absent
    exact fun h => hi ((mem_iff i).mpr ((cell_mem k s i).mp h))
  · intro i hi
    have mem := (cell_mem k s i).mpr ((mem_iff i).mp hi)
    have z := ProfileAUVWBasis.formalRate_eq_coord B (ProfileAUVWPrincipal.original_principal hB)
      r (cell k s) (permutation k i)
    simp only [mem,ite_true] at z
    change perCapita B r _ _ = 0 at z
    rw [original_growth hB r q _ hq heq i] at z
    exact (ProfileAUVWExclusion.growth_eq_perCapita p _ i).symm.trans
      ((mul_eq_zero.mp z).resolve_left
        (PositiveEquilibriumNormalization.speed_positive B q (diagonal_negative hB) hq _).ne')

theorem normalized_formalRate {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (s : Mask) (i : Fin 6) :
    let p := extract (normalizedDisplay k B q)
    formalRate B r (cell k s) (permutation k i) =
      PositiveEquilibriumNormalization.speed B q (permutation k i) *
        formalRate (ProfileAUVWExclusion.matrix p) (ProfileAUVWExclusion.intrinsic p)
          (ProfileARowCertificates.maskFace s.val) i := by
  intro p
  change perCapita B r _ _ = _
  rw [original_growth hB r q _ hq heq i, normalized_formal hB r q hq heq s]
  exact congrArg _ (ProfileAUVWExclusion.growth_eq_perCapita p _ i)

/-- At a physical face missing both species 4 and 5, at least one of them
invades. In particular this removes face 13's spurious double-loss branch
in the weak graph for every optional pattern. -/
theorem invader_four_or_five {p : ProfileAUVWExclusion.Parameters}
    (hp : ProfileAUVWExclusion.Positive p) (x : State) (out4 : x 4 = 0) (out5 : x 5 = 0)
    (res2 : x 2 = 0 ∨ ProfileAUVWExclusion.growth p x 2 = 0)
    (res3 : x 3 = 0 ∨ ProfileAUVWExclusion.growth p x 3 = 0) :
    0 < ProfileAUVWExclusion.growth p x 4 ∨ 0 < ProfileAUVWExclusion.growth p x 5 := by
  have below : x 3 < 1 := by
    rcases res3 with hz | h3
    · simp [hz]
    simp only [ProfileAUVWExclusion.growth, Matrix.cons_val,out4,mul_zero] at h3
    rcases res2 with hz | h2
    · rw [hz,mul_zero] at h3
      linarith [hp.h,hp.i]
    · simp only [ProfileAUVWExclusion.growth,Matrix.cons_val,out5,mul_zero] at h2
      have eqn : (1 + p.f*p.h)*(1 - x 3) = p.h*p.g + p.i := by
        linear_combination p.h*h2 + h3
      have positive : 0 < 1 + p.f*p.h := by linarith [mul_pos hp.f hp.h]
      apply sub_pos.mp ((mul_pos_iff_of_pos_left positive).mp ?_)
      rw [eqn]
      exact add_pos (mul_pos hp.h hp.g) hp.i
  by_cases gain : 0 < ProfileAUVWExclusion.growth p x 4
  · exact Or.inl gain
  · right
    simp only [ProfileAUVWExclusion.growth,Matrix.cons_val,out4,out5,mul_zero,not_lt] at gain ⊢
    have h0 : x 0 < 1 := by
      by_contra! large
      linarith [mul_le_mul_of_nonneg_left large hp.j.le]
    nlinarith only [mul_pos hp.k (sub_pos.mpr h0),mul_pos hp.l (sub_pos.mpr below),hp.w]

/-- Any two distinct positive-mass faces force a gain in a row resident
on the opposite face. Saturation then requires a third face with a loss
in that very row. This applies even to measures on different components. -/
theorem third_face_of_saturation {p : ProfileAUVWExclusion.Parameters}
    (hp : ProfileAUVWExclusion.Positive p) (L : Law p) {s t : Mask}
    (hst : s ≠ t) (hs : 0 < L.w s) (ht : 0 < L.w t)
    (sat : ∀ i, ∑ v, L.w v * ProfileAUVWExclusion.growth p (L.x v) i ≤ 0) :
    ∃ u, u ≠ s ∧ u ≠ t ∧ 0 < L.w u := by
  let g := fun v i => ProfileAUVWExclusion.growth p (L.x v) i
  have diff : L.x s - L.x t ≠ 0 := by
    intro equal
    have extMask : ∀ a b : Mask, (∀ i, resident a i = resident b i) → a = b := by decide
    apply hst (extMask s t ?_)
    intro i
    have eqi := congrFun (sub_eq_zero.mp equal) i
    cases ha : resident s i <;> cases hb : resident t i <;> try rfl
    · exact False.elim ((L.present t ht i hb).1.ne' (eqi.symm.trans (L.absent s hs i ha)))
    · exact False.elim ((L.present s hs i ha).1.ne' (eqi.trans (L.absent t ht i hb)))
  let B := ProfileAUVWExclusion.matrix p
  obtain ⟨i,hi⟩ := PrincipalGrowth.sign_of_nonzero (-B)
    (ProfileAUVWPrincipal.displayed_principal p hp) _ diff
  have rate : ((-B).mulVec (L.x s - L.x t)) i = g t i - g s i := by
    simp only [g,ProfileAUVWExclusion.growth_eq_perCapita, Matrix.mulVec, dotProduct,
      Matrix.neg_apply, Pi.sub_apply, neg_mul, mul_sub, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, B]
    ring
  rw [rate] at hi
  change 0 < (L.x s i - L.x t i) * (g t i - g s i) at hi
  have third {a b : Mask} (ha : 0 < L.w a) (gain : 0 < g a i) (zero : g b i = 0) :
      ∃ u, u ≠ a ∧ u ≠ b ∧ 0 < L.w u := by
    obtain ⟨u,hu,loss⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
      L.w (fun v => g v i) L.nonneg (sat i) a ha gain
    exact ⟨u,fun e => (e ▸ loss : g a i < 0).asymm gain,
      fun e => (ne_of_lt (e ▸ loss : g b i < 0)) zero,hu⟩
  cases a : resident s i <;> cases b : resident t i
  · simp [(L.absent s hs i a),(L.absent t ht i b)] at hi
  · obtain ⟨xt,zt⟩ := L.present t ht i b
    change g t i = 0 at zt
    have gain : 0 < g s i := by
      simpa [(L.absent s hs i a),zt, mul_pos_iff_of_pos_left xt] using hi
    exact third hs gain zt
  · obtain ⟨xs,zs⟩ := L.present s hs i a
    change g s i = 0 at zs
    have gain : 0 < g t i := by
      simpa [(L.absent t ht i b),zs, mul_pos_iff_of_pos_left xs] using hi
    obtain ⟨u,hut,hus,hu⟩ := third ht gain zs
    exact ⟨u,hus,hut,hu⟩
  · have zs : g s i = 0 := (L.present s hs i a).2
    have zt : g t i = 0 := (L.present t ht i b).2
    simp [zs,zt] at hi

theorem faceMean_eq_formalFace {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r U : State) (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (S : Face) (mass : 0 < InvariantPhysicalMeans.weight μ (populations U) S) :
    InvariantPhysicalMeans.faceMean μ (populations U) S = formalFace B r S := by
  obtain ⟨res,absent⟩ := (invariant_physical_decomposition B r U model μ inv).2.2.1 S mass
  apply formalFace_unique_of_det_ne_zero B r S
    (PrincipalRestriction.det_finset_pos (-B) (ProfileAUVWPrincipal.original_principal hB) S).ne'
  · exact absent
  · exact fun i hi => (res i hi).2

/-- On an active cell the actual formal rate equals the normalized growth
used by the atlas, multiplied by its own positive species speed. -/
theorem formalRate_eq {k : Relative} {B : Interaction} (hB : Realizes k B) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (s : Mask) (mass : 0 < weights k U μ s) (i : Fin 6) :
    formalRate B r (cell k s) (permutation k i) =
      PositiveEquilibriumNormalization.speed B q (permutation k i) *
        ProfileAUVWExclusion.growth (extract (normalizedDisplay k B q)) (normalizedMean k q U μ s) i := by
  unfold formalRate
  rw [← faceMean_eq_formalFace hB r U model μ inv (cell k s) mass]
  exact original_growth hB r q _ hq heq i

/-- A recurrent state of a given support in the interval hull gives a
recurrent state of that same support in K. Advancing to phase one avoids
requiring that K itself have positive measure. -/
theorem recurrent_point_of_mass (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (K : Set (CompactBoxFlow.Box U)) (step : MapsTo (model.flow 1) K K)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : MeasurePreserving (model.flow 1) μ μ)
    (carried : ∀ᵐ y ∂(μ : Measure _), y ∈ CompactFlowHull.hull model.flow 1 K)
    (S : Face) (mass : 0 < InvariantPhysicalMeans.weight μ (populations U) S) :
    ∃ z ∈ K, ProfileAStateSupport.support U z = S ∧
      MapClusterPt z atTop (fun n : ℕ => (model.flow 1)^[n] z) := by
  let P := InvariantPhysicalMeans.supportPartition (populations U)
  have pos := (InvariantSupportPartition.real_mass_pos_iff
    (μ : Measure (CompactBoxFlow.Box U)) P S).mp mass
  have meet := (frequently_ae_mem_iff.mpr pos.ne').and_eventually
    (carried.and inv.conservative.ae_frequently_mem_of_mem_nhds)
  obtain ⟨y,hy,⟨t,ht,x,hx,hyx⟩,returns⟩ := meet.exists
  let shift := model.flow (1 - t)
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have phase : shift y = model.flow 1 x := by
    rw [← hyx]
    simp only [shift,model.add _ hs _ ht.1,add_sub_cancel]
  refine ⟨shift y,phase ▸ step hx,?_,mapClusterPt_iff_frequently.mpr ?_⟩
  · ext i
    rw [ProfileAStateSupport.mem_support]
    have hyi : i ∈ S ↔ 0 < y.val i := hy i
    have pos_iff (z : CompactBoxFlow.Box U) : 0 < z.val i ↔ z.val i ≠ 0 :=
      ⟨ne_of_gt, fun hn => lt_of_le_of_ne (z.property.1 i) hn.symm⟩
    rw [hyi,pos_iff,pos_iff]
    exact not_congr (CompletePathSupport.flow_zero_iff B r U model i _ hs y)
  · intro O hO
    have cont : Continuous shift := model.continuous.comp (continuous_const.prodMk continuous_id)
    have comm : Semiconj shift (model.flow 1) (model.flow 1) := by
      intro z
      simp only [shift,model.add _ hs _ zero_le_one,model.add _ zero_le_one _ hs,add_comm (1:ℝ)]
    exact (returns (shift ⁻¹' O) (cont.continuousAt hO)).mono
      (fun n hn => by simpa only [Set.mem_preimage,comm.iterate_right n y] using hn)

end
end Maths.SixSpeciesClassification.ProfileAUVWLocalization
