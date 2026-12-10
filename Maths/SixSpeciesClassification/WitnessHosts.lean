import Maths.SixSpeciesClassification.WitnessReturn
import Maths.SixSpeciesClassification.ContractingWindows
import Maths.SixSpeciesClassification.PermanenceContract

namespace Maths.SixSpeciesClassification.WitnessHosts
open Set Filter Topology MeasureTheory Maths.Counterexample PerturbedBox
open RelayChain.Obstructions (Admissible Embeds)
noncomputable section

private def weights : Fin 6 → ℕ := ![0,17,2620,200,88,0]

private theorem weighted_zero (D : Interaction) (x : State) :
    (∑ i, (weights i : ℝ) * rate realWitness D intrinsic Maths.Counterexample.interior 0 x i) =
      transverseRate x := by
  simp only [rate_eq,zero_mul,add_zero,perCapita_witness]
  simp [Fin.sum_univ_succ, weights, transverseRate]
  ring

private theorem large_box (N : Set Orthant) (cN : IsCompact N) (D : Interaction) :
    ∃ U : State, (∀ z ∈ N, z.val ≤ U) ∧ Nonempty
      (Family realWitness D intrinsic Maths.Counterexample.interior U) := by
  obtain ⟨b,hb⟩ := cN.exists_bound_of_continuousOn (f := fun z : Orthant => z.val)
    continuous_subtype_val.continuousOn
  let B := 6 + max b 0
  have hB : 5 < B := by dsimp [B]; linarith [le_max_right b 0]
  have lb (i : Fin 6) : B ≤ upperBox B i := by
    fin_cases i <;> norm_num [upperBox] <;> linarith
  refine ⟨upperBox B,fun z hz i => (le_abs_self _).trans ((norm_le_pi_norm _ _).trans
    ((hb _ hz).trans ((show b ≤ B by dsimp [B]; linarith [le_max_left b 0]).trans (lb i)))),?_⟩
  apply family _ _ _ _ _ (fun i => by linarith [lb i])
  intro y hy i hi
  rw [perCapita_witness]
  have b1 := hy.2 0
  have b2 := hy.2 1
  have b3 := hy.2 2
  have b4 := hy.2 3
  have b6 := hy.2 5
  have n1 : 0 ≤ y 0 := hy.1 0
  have n5 : 0 ≤ y 4 := hy.1 4
  fin_cases i <;> norm_num [growth,upperBox] at * <;> linarith

/-- In every interaction direction, all sufficiently small positive
perturbations with this equilibrium-preserving adjustment fail permanence. -/
theorem perturbed_failure (D : Interaction) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ¬ Maths.LotkaVolterra.Permanent (matrix realWitness D s)
      (intrinsicAt intrinsic Maths.Counterexample.interior D s) := by
  let q := Maths.Counterexample.interior
  obtain ⟨N,L,cN,hL,start,base⟩ := WitnessReturn.witness_block
  obtain ⟨U,bounded,⟨F⟩⟩ := large_box N cN D
  let V := fun (s : ℝ) (z : Orthant) =>
    ∫ t in (0:ℝ)..L, ∑ i, (weights i : ℝ) * rate realWitness D intrinsic q s (F.flow s t z).val i
  have cV : Continuous (fun p : ℝ × Orthant => V p.1 p.2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    let f := fun p : (ℝ × Orthant) × ℝ => (F.flow p.1.1 p.2 p.1.2).val
    have cf : Continuous f := continuous_subtype_val.comp (F.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
    change Continuous (fun p : (ℝ × Orthant) × ℝ => ∑ i,
      (weights i : ℝ) * rate realWitness D intrinsic q p.1.1 (f p) i)
    unfold rate perCapita PerturbedBox.matrix intrinsicAt
    fun_prop
  have cRet : Continuous (fun p : ℝ × Orthant => F.flow p.1 L p.2) :=
    F.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have zero (z : Orthant) (hz : z ∈ N) (t : ℝ) (ht : 0 ≤ t) :
      F.flow 0 t z = orthantFlow t z := by
    apply Subtype.ext
    rw [orthantFlow_coe ht]
    apply F.agrees ⟨le_rfl,F.radius_pos.le⟩ z (bounded z hz) (globalOrbit z) (globalOrbit_spec z).1 _ t ht
    intro u hu i
    have hd := (globalOrbit_spec z).2 u hu i
    change HasDerivAt _ (_ * rate realWitness D intrinsic q 0 _ i) _
    simpa only [rate_eq,zero_mul,add_zero,perCapita_witness,field] using hd
  have good := uniform_open (p := (0:ℝ)) cN
    ((isOpen_interior.preimage cRet).inter (isOpen_lt cV continuous_const (g := fun _ => -(1/4:ℝ)))) (by
      intro z hz
      refine ⟨?_,?_⟩
      · change F.flow 0 L z ∈ _root_.interior N
        rw [zero z hz L hL.le]
        exact (base z hz).1
      · change V 0 z < -(1/4:ℝ)
        apply lt_of_eq_of_lt _ (base z hz).2
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hL.le] at ht
        simpa only [zero z hz t ht.1] using weighted_zero D (F.flow 0 t z).val)
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Icc 0 F.radius := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds F.radius_pos),
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with s hs hp using ⟨le_of_lt hp,le_of_lt hs⟩
  filter_upwards [good.filter_mono nhdsWithin_le_nhds,near] with s hs small
  apply ContractingWindows.not_permanent weights (Subtype.val '' N)
    (by obtain ⟨z,hz,hp⟩ := start; exact ⟨z.val,⟨z,hz,rfl⟩,hp⟩) hL (c := -(1/4:ℝ)) (by norm_num)
  intro x sol hx _
  obtain ⟨z,hz,eq⟩ := hx
  have agrees := F.agrees small z (bounded z hz) x eq.symm sol
  obtain ⟨ret,neg⟩ := hs z hz
  change V s z < -(1/4:ℝ) at neg
  refine ⟨⟨F.flow s L z,interior_subset ret,agrees L hL.le⟩,?_⟩
  apply le_of_eq_of_le _ neg.le
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hL.le] at ht
  change (∑ i, (weights i : ℝ) * rate realWitness D intrinsic q s (x t) i) = _
  rw [← agrees t ht.1]

/-- Keep every specified W6 sign and freely add further signed arrows.
A small filling of the missing entries has exactly the chosen host signs. -/
theorem aligned_host_failure (H : Interaction)
    (keep : ∀ i j, (realWitness i j < 0 → H i j < 0) ∧ (0 < realWitness i j → 0 < H i j)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  let D := fun i j => if realWitness i j = 0 then H i j else 0
  obtain ⟨s,bad,hs⟩ := ((perturbed_failure D).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  intro h
  apply bad (h _ _ _ ⟨Maths.Counterexample.interior,interior_pos,?_⟩)
  · intro i j
    rcases lt_trichotomy (realWitness i j) 0 with hn | he | hp
    · simp [PerturbedBox.matrix,D,hn.ne,hn,(keep i j).1 hn,not_lt_of_gt hn,not_lt_of_gt ((keep i j).1 hn)]
    · simp [PerturbedBox.matrix,D,he,mul_neg_iff,hs,hs.not_gt]
    · simp [PerturbedBox.matrix,D,hp.ne',hp,(keep i j).2 hp,not_lt_of_gt hp,not_lt_of_gt ((keep i j).2 hp)]
  · intro i
    change rate realWitness D intrinsic Maths.Counterexample.interior s Maths.Counterexample.interior i = 0
    simp [rate_eq,perCapita_witness,interior_growth_zero]

set_option maxRecDepth 32768 in
private theorem named_signs : ∀ s ∈ catalogue, s.name = "M1-out2-5-pos".toList →
    s.rows.length = 6 ∧ ∀ i j : Fin 6,
      (witnessA i j < 0 → s.integerEntry i j < 0) ∧ (0 < witnessA i j → 0 < s.integerEntry i j) := by
  decide +kernel

/-- Every admissible six-species host of the named W6 catalogue entry fails
the common ecological predicate. The signed embedding may relabel species
and the host may specify additional interactions of either sign. -/
theorem named_w6_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (admissible : Admissible (graph H hn)) {s : Seed} (listed : s ∈ catalogue)
    (name : s.name = "M1-out2-5-pos".toList) (copy : Embeds s.graph (graph H hn)) :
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
  have keep (i j : Fin 6) : (realWitness i j < 0 → J i j < 0) ∧ (0 < realWitness i j → 0 < J i j) := by
    by_cases hij : i = j
    · subst j
      have d : realWitness i i < 0 := by unfold realWitness; exact_mod_cast negative_diagonal i
      exact ⟨fun _ => neg i,fun h => False.elim (d.not_gt h)⟩
    let a := finCongr size.symm i
    let b := finCongr size.symm j
    have p := pres a b ((finCongr size.symm).injective.ne hij)
    erw [matrix_eq_code s a b] at p
    constructor
    · intro h
      apply p.2
      unfold realWitness at h
      exact_mod_cast (signs i j).1 (by exact_mod_cast h)
    · intro h
      apply p.1
      unfold realWitness at h
      exact_mod_cast (signs i j).2 (by exact_mod_cast h)
  intro h
  apply aligned_host_failure J keep
  apply (ecological_iff_common J).mp ((ecological_iff_of_admissible neg adm).mpr _)
  exact (qualitative_relabel_iff σ H).mpr (((ecological_iff_common H).mpr h).1)

end
end Maths.SixSpeciesClassification.WitnessHosts
