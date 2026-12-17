import Maths.SixSpeciesClassification.Hosts.CycleHostPerturbation
import Maths.LotkaVolterraRelayReduction.Catalogue.SampleN1
import Maths.LotkaVolterraRelayReduction.Catalogue.SampleN2
import Maths.Counterexample.Permanence

/-! The two pruned, original six-dimensional boundary cycles in the locked catalogue. -/
namespace CycleHosts
open Maths.Counterexample Maths.SixSpeciesClassification PerturbedBox
open Maths.LotkaVolterraRelayReduction CertifiedCycle Catalogue
open RelayChain.Obstructions (Embeds Admissible)
open Set Filter Topology
noncomputable section

inductive Family | N1 | N2

def Family.packet : Family → Packet 6 5 5
  | .N1 => SampleN1.sourceCycle
  | .N2 => SampleN2.sourceCycle
def Family.geometry : Family → Geometry 6 5
  | .N1 => SampleN1.sourceGeometry
  | .N2 => SampleN2.sourceGeometry
def Family.weights : Family → Fin 6 → ℕ
  | .N1 => ![1,1,4,5,100,13]
  | .N2 => ![1000,10,132,13,16,1]
def Family.point : Family → Fin 6 → ℚ
  | .N1 => ![7164264053/139466753,1267302146/139466753,3990380686/139466753,
      6860763133/139466753,2629313631/139466753,6725020733/139466753]
  | .N2 => ![23,43,8,13,40,25]
def Family.seed : Family → Seed
  | .N1 => catalogue[41]'(by decide +kernel)
  | .N2 => catalogue[42]'(by decide +kernel)

theorem catalogue_names : Family.N1.seed.name = "N1".toList ∧ Family.N2.seed.name = "N2".toList := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem data (f : Family) :
    f.seed.rows.length = 6 ∧ (∀ i j : Fin 6, (f.packet.A i j < 0 ↔ f.seed.integerEntry i j < 0) ∧
      (0 < f.packet.A i j ↔ 0 < f.seed.integerEntry i j)) ∧ (∀ i, f.packet.A i i < 0) ∧
    (∀ i, 0 < f.point i ∧ f.packet.r i + ∑ j, f.packet.A i j * f.point j = 0) ∧
    (∀ a, ∑ i, (f.weights i : ℚ) * (f.packet.r i + ∑ j, f.packet.A i j * f.packet.node a j) < 0) := by
  cases f <;> decide +kernel

theorem perturbed_failure (f : Family) (D : Interaction) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ¬ Maths.LotkaVolterra.Permanent (matrix (coefficients f.packet) D s)
      (intrinsicAt (intrinsicRates f.packet) (fun i => (f.point i : ℝ)) D s) := by
  apply cycle_perturbed_failure f.packet f.geometry _ _ _ f.weights (data f).2.2.2.2
  · cases f
    · exact SampleN1.elimination.2.1
    · exact SampleN2.elimination.2.1
  · cases f
    · exact SampleN1.sourceGeometry_valid.1
    · exact SampleN2.sourceGeometry_valid.1
  · cases f
    · exact SampleN1.sourceCaps_strict
    · exact SampleN2.sourceCaps_strict

private theorem aligned_failure (f : Family) (H : Interaction)
    (keep : ∀ i j, (coefficients f.packet i j < 0 → H i j < 0) ∧
      (0 < coefficients f.packet i j → 0 < H i j)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  let A := coefficients f.packet
  let D := fun i j => if A i j = 0 then H i j else 0
  obtain ⟨s,bad,hs⟩ := ((perturbed_failure f D).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  let q := fun i => (f.point i : ℝ)
  have eq := (data f).2.2.2.1
  intro permanent
  have positive (i) : 0 < q i := Rat.cast_pos.mpr (eq i).1
  apply bad (permanent _ _ _ ⟨q,positive,?_⟩)
  · intro i j
    change (matrix A D s i j < 0 ↔ H i j < 0) ∧ (0 < matrix A D s i j ↔ 0 < H i j)
    change ∀ i j, (A i j < 0 → H i j < 0) ∧ (0 < A i j → 0 < H i j) at keep
    rcases lt_trichotomy (A i j) 0 with hn | he | hp
    · simp [PerturbedBox.matrix,D,hn.ne,hn,(keep i j).1 hn,not_lt_of_gt hn,not_lt_of_gt ((keep i j).1 hn)]
    · simp [PerturbedBox.matrix,D,he,mul_neg_iff,hs,hs.not_gt]
    · simp [PerturbedBox.matrix,D,hp.ne',hp,(keep i j).2 hp,not_lt_of_gt hp,not_lt_of_gt ((keep i j).2 hp)]
  · intro i
    change rate A D (intrinsicRates f.packet) q s q i = 0
    simp only [rate_eq,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
    change (f.packet.r i : ℝ) + ∑ j, (f.packet.A i j : ℝ) * (f.point j : ℝ) = 0
    exact_mod_cast (eq i).2

/-- The embedding may relabel species and the host may fill any previously
zero off-diagonal entries consistently with admissibility. -/
theorem host_failure (f : Family) {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds f.seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨size,signs,diag,_,_⟩ := data f
  obtain ⟨loc,pres⟩ := copy
  let e : Fin 6 ↪ Fin 6 := (finCongr size.symm).toEmbedding.trans loc
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective e ⟨e.injective,Finite.surjective_of_injective e.injective⟩
  let J := relabel σ H
  have neg (i : Fin 6) : J i i < 0 := hn (σ i)
  have sub : Embeds (graph J neg) (graph H hn) := ⟨σ.toEmbedding,fun _ _ _ => ⟨id,id⟩⟩
  have adm : Admissible (graph J neg) := RelayChain.Obstructions.admissible_of_embedding sub ha
  have keep (i j : Fin 6) : (coefficients f.packet i j < 0 → J i j < 0) ∧
      (0 < coefficients f.packet i j → 0 < J i j) := by
    by_cases hij : i = j
    · subst j
      have d : coefficients f.packet i i < 0 := by exact_mod_cast diag i
      exact ⟨fun _ => neg i,fun h => False.elim (d.not_gt h)⟩
    let a := finCongr size.symm i
    let b := finCongr size.symm j
    have p := pres a b ((finCongr size.symm).injective.ne hij)
    erw [matrix_eq_code f.seed a b] at p
    constructor
    · intro h
      apply p.2
      exact_mod_cast (signs i j).1.mp (by exact_mod_cast h)
    · intro h
      apply p.1
      exact_mod_cast (signs i j).2.mp (by exact_mod_cast h)
  intro h
  apply aligned_failure f J keep
  have hj := (qualitative_relabel_iff σ H).mpr (qualitative_of_common h)
  have eco := (ecological_iff_of_admissible neg adm).mpr hj
  intro B signs r eq
  exact ⟨eco.2 B signs r eq,(permanent_iff_eventual_box B r).mp (hj B signs r eq)⟩

theorem N1_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds Family.N1.seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := host_failure .N1 hn ha copy

theorem N2_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds Family.N2.seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := host_failure .N2 hn ha copy

theorem N1_or_N2_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds Family.N1.seed.graph (graph H hn) ∨
      Embeds Family.N2.seed.graph (graph H hn)) : ¬ Maths.LotkaVolterra.QualitativelyPermanent H :=
  copy.elim (N1_host_failure hn ha) (N2_host_failure hn ha)

#print axioms strict_return
#print axioms cycle_perturbed_failure
#print axioms catalogue_names
#print axioms perturbed_failure
#print axioms N1_host_failure
#print axioms N2_host_failure
#print axioms N1_or_N2_host_failure
end
end CycleHosts
