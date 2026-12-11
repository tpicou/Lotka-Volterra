import Maths.SixSpeciesClassification.Hosts.MotifProjection
import Maths.SixSpeciesClassification.Hosts.MotifRow1
import Maths.SixSpeciesClassification.Hosts.MotifRow2
import Maths.SixSpeciesClassification.Hosts.MotifRow3
import Maths.SixSpeciesClassification.Hosts.MotifRow4
import Mathlib.Logic.Equiv.Fintype

/-! The original motifs on five species and arbitrary signed embeddings in six species. -/
namespace MotifHosts
open RelayHosts SupportCharts Maths.Counterexample Maths.SixSpeciesClassification
open RelayChain.Obstructions (Admissible Embeds)
noncomputable section

def packets : Fin 4 → { F : Packet // F.Checks (motifRow F) } :=
  ![⟨MotifRow1.data, MotifRow1.checked⟩, ⟨MotifRow2.data, MotifRow2.checked⟩,
    ⟨MotifRow3.data, MotifRow3.checked⟩, ⟨MotifRow4.data, MotifRow4.checked⟩]

def motif (i : Fin 4) : Seed := (packets i).val.seed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem motif_catalogue :
    (∀ s ∈ catalogue, s.rows.length = 5 ↔ ∃ i, s = motif i) ∧
    (∀ i, (motif i).name = (!["M1", "M2", "M3", "M4"] i).toList) := by
  decide +kernel

private theorem packet_host_failure (F : Packet) (ok : F.Checks (motifRow F))
    {H : Interaction} (hn : ∀ i, H i i < 0) (ha : Admissible (graph H hn))
    (copy : Embeds F.seed.graph (graph H hn)) : ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨loc,pres⟩ := copy
  let e := finCongr ok.catalogueRow.2.1.symm
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin 5 => i.castSucc)
    (fun i => loc (e i)) (Fin.castSucc_injective 5) (loc.injective.comp e.injective)
  let J := relabel σ H
  have neg (i : Fin 6) : J i i < 0 := hn (σ i)
  have sub : Embeds (graph J neg) (graph H hn) := ⟨σ.toEmbedding,fun _ _ _ => ⟨id,id⟩⟩
  have adm : Admissible (graph J neg) := RelayChain.Obstructions.admissible_of_embedding sub ha
  have keep (i j : Fin 6) : (F.A i j < 0 → J i j < 0) ∧ (0 < F.A i j → 0 < J i j) := by
    by_cases same : i = j
    · subst j
      exact ⟨fun _ => neg i, fun h => False.elim (((F.witness ok).diagonal i).not_gt h)⟩
    by_cases hi : i.val < 5
    · by_cases hj : j.val < 5
      · let a : Fin 5 := ⟨i,hi⟩
        let b : Fin 5 := ⟨j,hj⟩
        have ne : a ≠ b := fun eq => same (congrArg Fin.castSucc eq)
        have p := pres (e a) (e b) (e.injective.ne ne)
        rw [matrix_eq_code] at p
        change (0 < (F.seed.integerEntry i j : ℝ) → 0 < H (loc (e a)) (loc (e b))) ∧
          ((F.seed.integerEntry i j : ℝ) < 0 → H (loc (e a)) (loc (e b)) < 0) at p
        change (F.A i j < 0 → H (σ a.castSucc) (σ b.castSucc) < 0) ∧
          (0 < F.A i j → 0 < H (σ a.castSucc) (σ b.castSucc))
        rw [hσ a, hσ b]
        constructor
        · intro h
          unfold Packet.A at h
          apply p.2
          exact_mod_cast (ok.catalogueRow.2.2.1 i j).1.mp (by exact_mod_cast h)
        · intro h
          unfold Packet.A at h
          apply p.1
          exact_mod_cast (ok.catalogueRow.2.2.1 i j).2.mp (by exact_mod_cast h)
      · have ej : j = 5 := Fin.ext (by change j.val = 5; omega)
        subst j
        have eq := (ok.catalogueRow.2.2.2.1 ⟨i,hi⟩).1
        change F.interaction i 5 = 0 at eq
        simp [Packet.A,eq]
    · have ei : i = 5 := Fin.ext (by change i.val = 5; omega)
      subst i
      have hj : j.val < 5 := by
        by_contra! h
        exact same (Fin.ext (by change 5 = j.val; omega))
      have eq := (ok.catalogueRow.2.2.2.1 ⟨j,hj⟩).2
      change F.interaction 5 j = 0 at eq
      simp [Packet.A,eq]
  intro hp
  apply SupportCharts.aligned_failure (F.witness ok) (F.face 63) (positive_equilibrium F ok) J keep
  have hj := (qualitative_relabel_iff σ H).mpr (qualitative_of_common hp)
  have eco := (ecological_iff_of_admissible neg adm).mpr hj
  intro B signs r eq
  exact ⟨eco.2 B signs r eq, (permanent_iff_eventual_box B r).mp (hj B signs r eq)⟩

theorem motif_seed_failure (i : Fin 4) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun a b : Fin 5 => ((motif i).integerEntry a b : ℝ)) :=
  original_failure _ (packets i).property

theorem motif_host_failure (i : Fin 4) {H : Interaction} (hn : ∀ j, H j j < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds (motif i).graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H :=
  packet_host_failure _ (packets i).property hn ha copy

theorem five_species_host_failure {s : Seed} (listed : s ∈ catalogue) (size : s.rows.length = 5)
    {H : Interaction} (hn : ∀ j, H j j < 0) (ha : Admissible (graph H hn))
    (copy : Embeds s.graph (graph H hn)) : ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨i,rfl⟩ := (motif_catalogue.1 s listed).mp size
  exact motif_host_failure i hn ha copy

#print axioms core_nonpermanent
#print axioms motif_catalogue
#print axioms motif_seed_failure
#print axioms motif_host_failure
#print axioms five_species_host_failure
end
end MotifHosts
