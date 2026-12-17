import Maths.SixSpeciesClassification.Hosts.SupportChartReturn
import Maths.SixSpeciesClassification.Hosts.CycleHostPerturbation
import Maths.Counterexample.Permanence

/-! A strict return survives equilibrium-preserving fillings and signed relabelings. -/
namespace SupportCharts
open Maths.Counterexample Maths.SixSpeciesClassification PerturbedBox ProfileACompactFlow
open Set Filter Topology
open RelayChain.Obstructions (Embeds Admissible)
noncomputable section

variable {n k : ℕ} {L : Layout n k}

theorem perturbed_failure (F : Witness L) (q : State) (D : Interaction) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ¬ Maths.LotkaVolterra.Permanent (matrix F.A D s) (intrinsicAt F.r q D s) := by
  obtain ⟨U,hu,walls,⟨m⟩⟩ := actual_box F
  obtain ⟨L,T,cL,hT,start,ret⟩ := strict_strip F hu m
  let model : RelayChain.BoxFlow.Model (vectorField F.A F.r) U :=
    ⟨m.flow,m.continuous,m.zero,m.add,m.deriv,m.agrees⟩
  apply CycleHosts.perturb_return_of_strict_image F.A D F.r q U F.w
    (fun i => zero_lt_one.trans_le (hu i)) walls model L cL T (-(1/2:ℝ)*T) hT
    (mul_neg_of_neg_of_pos (by norm_num) hT) start
  · intro y _ i
    apply lt_of_le_of_ne ((m.flow T y).property.2 i)
    intro eq
    have mx : IsLocalMax (fun t => (m.flow t y).val i) T :=
      Eventually.of_forall fun t => ((m.flow t y).property.2 i).trans_eq eq.symm
    have zero := mx.hasDerivAt_eq_zero (hasDerivAt_pi.mp (m.deriv y T hT) i)
    exact (mul_neg_of_pos_of_neg (eq.symm ▸ zero_lt_one.trans_le (hu i))
      (walls _ (m.flow T y).property i eq)).ne zero
  · intro y hy
    refine ⟨(ret y hy).1,?_⟩
    simpa only [model, observable_apply, ResidentMeanBridge.affineGrowth, perCapita] using (ret y hy).2

theorem aligned_failure (F : Witness L) (q : State) (hq : (∀ i, 0 < q i) ∧ (∀ i, perCapita F.A F.r q i = 0)) (H : Interaction)
    (keep : ∀ i j, (F.A i j < 0 → H i j < 0) ∧
      (0 < F.A i j → 0 < H i j)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  let B := F.A
  let D := fun i j => if B i j = 0 then H i j else 0
  obtain ⟨s,bad,hs⟩ := ((perturbed_failure F q D).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  intro permanent
  apply bad (permanent _ _ _ ⟨q,hq.1,?_⟩)
  · intro i j
    change (matrix B D s i j < 0 ↔ H i j < 0) ∧ (0 < matrix B D s i j ↔ 0 < H i j)
    change ∀ i j, (B i j < 0 → H i j < 0) ∧ (0 < B i j → 0 < H i j) at keep
    rcases lt_trichotomy (B i j) 0 with hn | he | hp
    · simp [PerturbedBox.matrix,D,hn.ne,hn,(keep i j).1 hn,not_lt_of_gt hn,not_lt_of_gt ((keep i j).1 hn)]
    · simp [PerturbedBox.matrix,D,he,mul_neg_iff,hs,hs.not_gt]
    · simp [PerturbedBox.matrix,D,hp.ne',hp,(keep i j).2 hp,not_lt_of_gt hp,not_lt_of_gt ((keep i j).2 hp)]
  · intro i
    change rate B D F.r q s q i = 0
    simp [rate_eq,B,hq.2 i]

/-- The embedding may relabel species and the host may fill any previously
zero off-diagonal entries consistently with admissibility. -/
theorem host_failure (F : Witness L) (q : State) (hq : (∀ i, 0 < q i) ∧ (∀ i, perCapita F.A F.r q i = 0))
    (s : Seed) (size : s.rows.length = 6)
    (entrySigns : ∀ i j : Fin 6, (F.A i j < 0 → s.integerEntry i j < 0) ∧ (0 < F.A i j → 0 < s.integerEntry i j)) {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds s.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨loc,pres⟩ := copy
  let e : Fin 6 ↪ Fin 6 := (finCongr size.symm).toEmbedding.trans loc
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective e ⟨e.injective,Finite.surjective_of_injective e.injective⟩
  let J := relabel σ H
  have neg (i : Fin 6) : J i i < 0 := hn (σ i)
  have sub : Embeds (graph J neg) (graph H hn) := ⟨σ.toEmbedding,fun _ _ _ => ⟨id,id⟩⟩
  have adm : Admissible (graph J neg) := RelayChain.Obstructions.admissible_of_embedding sub ha
  have keep (i j : Fin 6) : (F.A i j < 0 → J i j < 0) ∧
      (0 < F.A i j → 0 < J i j) := by
    by_cases hij : i = j
    · subst j
      have d := F.diagonal i
      exact ⟨fun _ => neg i,fun h => False.elim (d.not_gt h)⟩
    let a := finCongr size.symm i
    let b := finCongr size.symm j
    have p := pres a b ((finCongr size.symm).injective.ne hij)
    erw [matrix_eq_code s a b] at p
    constructor
    · intro h
      apply p.2
      exact_mod_cast (entrySigns i j).1 h
    · intro h
      apply p.1
      exact_mod_cast (entrySigns i j).2 h
  intro h
  apply aligned_failure F q hq J keep
  have hj := (qualitative_relabel_iff σ H).mpr (qualitative_of_common h)
  have eco := (ecological_iff_of_admissible neg adm).mpr hj
  intro B signs r eq
  exact ⟨eco.2 B signs r eq,(permanent_iff_eventual_box B r).mp (hj B signs r eq)⟩


end
end SupportCharts
