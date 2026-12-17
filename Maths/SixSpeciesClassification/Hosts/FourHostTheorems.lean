import Maths.SixSpeciesClassification.Hosts.FourHostReturn
import Maths.SixSpeciesClassification.Hosts.SupportChartHosts
import Maths.Counterexample.Permanence

/-! The full six-species systems and all their admissible signed hosts. -/
namespace FourHosts
open Maths.Counterexample Maths.SixSpeciesClassification PerturbedBox ProfileACompactFlow
open Set Filter Topology
open RelayChain.Obstructions (Embeds Admissible)
noncomputable section

def Family.seed : Family → Seed
  | .F2 => catalogue[46]'(by decide +kernel)
  | .F1 => catalogue[45]'(by decide +kernel)

theorem catalogue_names : Family.F2.seed.name = "F2".toList ∧ Family.F1.seed.name = "F1".toList := by
  decide +kernel

private theorem signs (f : Family) : f.seed.rows.length = 6 ∧
    (∀ i j : Fin 6, (interaction f i j < 0 ↔ f.seed.integerEntry i j < 0) ∧
      (0 < interaction f i j ↔ 0 < f.seed.integerEntry i j)) ∧ (∀ i, interaction f i i < 0) := by
  cases f <;> decide +kernel

theorem perturbed_failure (f : Family) (D : Interaction) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ¬ Maths.LotkaVolterra.Permanent (matrix (A f) D s) (intrinsicAt (r f) (face f 63) D s) :=
  SupportCharts.perturbed_failure (witness f) (face f 63) D

private theorem aligned_failure (f : Family) (H : Interaction)
    (keep : ∀ i j, (A f i j < 0 → H i j < 0) ∧
      (0 < A f i j → 0 < H i j)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H :=
  SupportCharts.aligned_failure (witness f) (face f 63) (positive_equilibrium f) H keep

theorem host_failure (f : Family) {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds f.seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  apply SupportCharts.host_failure (witness f) (face f 63) (positive_equilibrium f) f.seed (signs f).1 _ hn ha copy
  intro i j
  change (A f i j < 0 → _) ∧ (0 < A f i j → _)
  unfold A
  constructor
  · intro h
    exact ((signs f).2.1 i j).1.mp (by exact_mod_cast h)
  · intro h
    exact ((signs f).2.1 i j).2.mp (by exact_mod_cast h)

theorem F2_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds Family.F2.seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := host_failure .F2 hn ha copy

theorem F1_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds Family.F1.seed.graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := host_failure .F1 hn ha copy

theorem F2_or_F1_host_failure {H : Interaction} (hn : ∀ i, H i i < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds Family.F2.seed.graph (graph H hn) ∨
      Embeds Family.F1.seed.graph (graph H hn)) : ¬ Maths.LotkaVolterra.QualitativelyPermanent H :=
  copy.elim (F2_host_failure hn ha) (F1_host_failure hn ha)

theorem seed_failure (f : Family) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun i j : Species => (f.seed.integerEntry i j : ℝ)) := by
  apply aligned_failure f
  intro i j
  constructor
  · intro h
    unfold A at h
    exact_mod_cast ((signs f).2.1 i j).1.mp (by exact_mod_cast h)
  · intro h
    unfold A at h
    exact_mod_cast ((signs f).2.1 i j).2.mp (by exact_mod_cast h)

#print axioms arithmetic
#print axioms strict_strip
#print axioms perturbed_failure
#print axioms catalogue_names
#print axioms F2_host_failure
#print axioms F1_host_failure
#print axioms F2_or_F1_host_failure
#print axioms seed_failure
end
end FourHosts
