import Maths.SixSpeciesClassification.Hosts.B1Nonpermanence
import Maths.SixSpeciesClassification.PerturbedBox
import Maths.Counterexample.Permanence

/-! Equilibrium-preserving perturbations of B1 and signed embeddings in six species. -/
namespace B1Localization
open Maths.Counterexample Maths.SixSpeciesClassification
open B1Realization ProfileACompactFlow PerturbedBox Set Filter Topology MeasureTheory
open RelayChain.Obstructions (Admissible Embeds)
noncomputable section

private def orth {U : State} (y : Box U) : Orthant := ⟨y.val,y.property.1⟩

private def clip {U : State} (hu : 0 ≤ U) (z : Orthant) : Box U :=
  ⟨fun i => min (z.val i) (U i),
    fun i => le_min (z.property i) (hu i),fun _ => min_le_right ..⟩

private theorem clip_eq {U : State} (hu : 0 ≤ U) {z : Orthant} (hz : z.val ≤ U) :
    (clip hu z).val = z.val := funext fun i => min_eq_left (hz i)

/-- With a strictly inward field, every positive-time endpoint is strictly
below all the upper walls, including for starts on those walls. -/
private theorem below_walls {U : State} (hu : ∀ i, 0 < U i)
    (walls : ∀ x ∈ Icc 0 U, ∀ i, x i = U i → perCapita A r x i < 0)
    (m : Flow U) (y : Box U) {T : ℝ} (hT : 0 < T) (i : Fin 6) :
    (m.flow T y).val i < U i := by
  apply lt_of_le_of_ne ((m.flow T y).property.2 i)
  intro eq
  have mx : IsLocalMax (fun t => (m.flow t y).val i) T :=
    Eventually.of_forall fun t => ((m.flow t y).property.2 i).trans_eq eq.symm
  have zero := mx.hasDerivAt_eq_zero (hasDerivAt_pi.mp (m.deriv y T hT) i)
  exact (mul_neg_of_pos_of_neg (eq.symm ▸ hu i)
    (walls _ (m.flow T y).property i eq)).ne zero

/-- All sufficiently small positive perturbations in any fixed matrix
direction fail permanence when the rates are adjusted to keep the equilibrium. -/
theorem B1_perturbed_failure (D : Interaction) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ¬ Maths.LotkaVolterra.Permanent (matrix A D s) (intrinsicAt r (face 63) D s) := by
  let q := face 63
  obtain ⟨U,hu,walls,⟨m⟩⟩ := actual_box
  have pos (i : Fin 6) : 0 < U i := zero_lt_one.trans_le (hu i)
  have nn : 0 ≤ U := fun i => (pos i).le
  obtain ⟨L,T,cL,hT,⟨z,hz,hp⟩,ret⟩ := strict_strip hu m
  obtain ⟨F⟩ := family A D r q U pos walls
  let path := fun (s t : ℝ) (y : Box U) => F.flow s t (orth y)
  have co : Continuous (orth (U:=U)) := continuous_subtype_val.subtype_mk _
  have cp : Continuous (fun p : (ℝ × Box U) × ℝ => path p.1.1 p.2 p.1.2) :=
    F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (co.comp (continuous_snd.comp continuous_fst))))
  let R := fun p : ℝ × Box U => path p.1 T p.2
  have cR : Continuous R := cp.comp (continuous_id.prodMk continuous_const)
  let V := fun p : ℝ × Box U => ∫ t in (0:ℝ)..T,
    ∑ i, (w i : ℝ) * rate A D r q p.1 (path p.1 t p.2).val i
  have cV : Continuous V := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    let f := fun p : (ℝ × Box U) × ℝ => (path p.1.1 p.2 p.1.2).val
    have cv : Continuous f := continuous_subtype_val.comp cp
    change Continuous (fun p : (ℝ × Box U) × ℝ => ∑ i, (w i : ℝ) * rate A D r q p.1.1 (f p) i)
    unfold rate perCapita PerturbedBox.matrix intrinsicAt
    fun_prop
  have zero (y : Box U) (t : ℝ) (ht : 0 ≤ t) : (path 0 t y).val = (m.flow t y).val := by
    have cont := continuous_subtype_val.comp (m.continuous.comp (continuous_id.prodMk (continuous_const (y:=y))))
    obtain ⟨x,sol,eq⟩ := Maths.LotkaVolterra.extend_forward (A:=A) (r:=r) cont.continuousOn
      (fun u h => hasDerivAt_pi.mp (m.deriv y u h))
    have init : x 0 = y.val := (eq 0 le_rfl).trans (congrArg Subtype.val (m.zero y))
    apply Eq.trans _ (eq t ht)
    apply F.agrees ⟨le_rfl,F.radius_pos.le⟩ (orth y) y.property.2 x init _ t ht
    rw [show matrix A D 0 = A by funext i j; simp [PerturbedBox.matrix],
      show intrinsicAt r q D 0 = r by funext i; simp [intrinsicAt]]
    exact sol
  have cClip : Continuous (clip nn) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).min continuous_const
  let top := ⋂ i : Fin 6, {p : ℝ × Box U | (R p).val i < U i}
  have opTop : IsOpen top := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).comp (continuous_subtype_val.comp cR)) continuous_const
  let O := (clip nn ∘ R) ⁻¹' _root_.interior L ∩ top ∩ {p | V p < -(139/400:ℝ)*T}
  have op : IsOpen O := ((isOpen_interior.preimage (cClip.comp cR)).inter opTop).inter
    (isOpen_lt cV continuous_const)
  have good := uniform_open (p := (0:ℝ)) cL op (by
    intro y hy
    obtain ⟨back,decay⟩ := ret y hy
    have same := zero y T hT.le
    have bound : (R (0,y)).val ≤ U := same ▸ (m.flow T y).property.2
    refine ⟨⟨?_,mem_iInter.mpr fun i => ?_⟩,?_⟩
    · change clip nn (R (0,y)) ∈ _root_.interior L
      rwa [show clip nn (R (0,y)) = m.flow T y from Subtype.ext ((clip_eq nn bound).trans same)]
    · change (path 0 T y).val i < U i
      rw [same]
      exact below_walls pos walls m y hT i
    · apply lt_of_eq_of_lt _ decay
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      simp only [zero y t ht.1,rate_eq,zero_mul,add_zero,observable_apply]
      rfl)
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Icc 0 F.radius := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds F.radius_pos),
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with s hs hp using ⟨le_of_lt hp,le_of_lt hs⟩
  filter_upwards [good.filter_mono nhdsWithin_le_nhds,near] with s hs small
  apply ContractingWindows.not_permanent w (Subtype.val '' L) ⟨z.val,⟨z,hz,rfl⟩,hp⟩ hT
    (c := -(139/400:ℝ)*T) (mul_neg_of_neg_of_pos (by norm_num) hT)
  rintro x sol ⟨y,hy,init⟩ _
  obtain ⟨⟨back,upper⟩,neg⟩ := hs y hy
  have agrees := F.agrees small (orth y) y.property.2 x init.symm sol
  have bound (i : Fin 6) : (R (s,y)).val i ≤ U i := (show _ < _ from mem_iInter.mp upper i).le
  refine ⟨⟨clip nn (R (s,y)),interior_subset back,(clip_eq nn bound).trans (agrees T hT.le)⟩,?_⟩
  apply le_of_eq_of_le _ (show V (s,y) < _ from neg).le
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT.le] at ht
  change (∑ i, (w i : ℝ) * rate A D r q s (x t) i) = _
  rw [← agrees t ht.1]

/-- Fill only zero entries. Every prescribed B1 sign survives and the
perturbed system has exactly the host signs, including the host zeros. -/
theorem aligned_B1_host_failure (H : Interaction)
    (keep : ∀ i j, (A i j < 0 → H i j < 0) ∧ (0 < A i j → 0 < H i j)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  let D := fun i j => if A i j = 0 then H i j else 0
  obtain ⟨s,bad,hs⟩ := ((B1_perturbed_failure D).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  intro h
  apply bad (h _ _ _ ⟨face 63,positive_equilibrium.1,?_⟩)
  · intro i j
    rcases lt_trichotomy (A i j) 0 with hn | he | hp
    · simp [PerturbedBox.matrix,D,hn.ne,hn,(keep i j).1 hn,not_lt_of_gt hn,not_lt_of_gt ((keep i j).1 hn)]
    · simp [PerturbedBox.matrix,D,he,mul_neg_iff,hs,hs.not_gt]
    · simp [PerturbedBox.matrix,D,hp.ne',hp,(keep i j).2 hp,not_lt_of_gt hp,not_lt_of_gt ((keep i j).2 hp)]
  · intro i
    change rate A D r (face 63) s (face 63) i = 0
    simp [rate_eq,positive_equilibrium.2]

set_option maxRecDepth 32768 in
private theorem named_signs : ∀ s ∈ catalogue, s.name = "B1".toList →
    s.rows.length = 6 ∧ ∀ i j : Fin 6,
      (Terminal.b1.interaction i j < 0 → s.integerEntry i j < 0) ∧
      (0 < Terminal.b1.interaction i j → 0 < s.integerEntry i j) := by decide +kernel

theorem named_B1_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (admissible : Admissible (graph H hn)) {s : Seed} (listed : s ∈ catalogue)
    (name : s.name = "B1".toList) (copy : Embeds s.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨size,signs⟩ := named_signs s listed name
  obtain ⟨f,pres⟩ := copy
  let e : Fin 6 ↪ Fin 6 := (finCongr size.symm).toEmbedding.trans f
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective e ⟨e.injective,Finite.surjective_of_injective e.injective⟩
  let J := relabel σ H
  have neg (i : Fin 6) : J i i < 0 := hn (σ i)
  have sub : Embeds (graph J neg) (graph H hn) :=
    ⟨σ.toEmbedding,fun _ _ _ => ⟨id,id⟩⟩
  have adm : Admissible (graph J neg) := RelayChain.Obstructions.admissible_of_embedding sub admissible
  have keep (i j : Fin 6) : (A i j < 0 → J i j < 0) ∧ (0 < A i j → 0 < J i j) := by
    by_cases hij : i = j
    · subst j
      have d : ∀ k : Fin 6, Terminal.b1.interaction k k < 0 := by decide +kernel
      have dn : A i i < 0 := by unfold A; exact_mod_cast d i
      exact ⟨fun _ => neg i,fun h => False.elim (dn.not_gt h)⟩
    let a := finCongr size.symm i
    let b := finCongr size.symm j
    have p := pres a b ((finCongr size.symm).injective.ne hij)
    erw [matrix_eq_code s a b] at p
    constructor
    · intro h
      apply p.2
      unfold A at h
      exact_mod_cast (signs i j).1 (by exact_mod_cast h)
    · intro h
      apply p.1
      unfold A at h
      exact_mod_cast (signs i j).2 (by exact_mod_cast h)
  intro h
  apply aligned_B1_host_failure J keep
  have hj := (qualitative_relabel_iff σ H).mpr (qualitative_of_common h)
  have eco := (ecological_iff_of_admissible neg adm).mpr hj
  intro B signs g eq
  exact ⟨eco.2 B signs g eq,(permanent_iff_eventual_box B g).mp (hj B signs g eq)⟩

/-- Every admissible six-species sign pattern containing the locked B1
catalogue entry, under any signed embedding, fails qualitative permanence. -/
theorem B1_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (admissible : Admissible (graph H hn)) (copy : Embeds B1seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H :=
  named_B1_host_failure hn admissible (List.getElem_mem _) (by decide +kernel) copy

#print axioms B1_perturbed_failure
#print axioms aligned_B1_host_failure
#print axioms named_B1_host_failure
#print axioms B1_host_failure

end
end B1Localization
