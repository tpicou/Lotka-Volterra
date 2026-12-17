import Maths.SixSpeciesClassification.Hosts.SupportChartHosts
import Maths.SixSpeciesClassification.Hosts.RelayRow04
import Maths.SixSpeciesClassification.Hosts.RelayRow05
import Maths.SixSpeciesClassification.Hosts.RelayRow06
import Maths.SixSpeciesClassification.Hosts.RelayRow07
import Maths.SixSpeciesClassification.Hosts.RelayRow08
import Maths.SixSpeciesClassification.Hosts.RelayRow09
import Maths.SixSpeciesClassification.Hosts.RelayRow10
import Maths.SixSpeciesClassification.Hosts.RelayRow11
import Maths.SixSpeciesClassification.Hosts.RelayRow12
import Maths.SixSpeciesClassification.Hosts.RelayRow13
import Maths.SixSpeciesClassification.Hosts.RelayRow14
import Maths.SixSpeciesClassification.Hosts.RelayRow15
import Maths.SixSpeciesClassification.Hosts.RelayRow16
import Maths.SixSpeciesClassification.Hosts.RelayRow17
import Maths.SixSpeciesClassification.Hosts.RelayRow18
import Maths.SixSpeciesClassification.Hosts.RelayRow19
import Maths.SixSpeciesClassification.Hosts.RelayRow20
import Maths.SixSpeciesClassification.Hosts.RelayRow21
import Maths.SixSpeciesClassification.Hosts.RelayRow22
import Maths.SixSpeciesClassification.Hosts.RelayRow23
import Maths.SixSpeciesClassification.Hosts.RelayRow24
import Maths.SixSpeciesClassification.Hosts.RelayRow25
import Maths.SixSpeciesClassification.Hosts.RelayRow26
import Maths.SixSpeciesClassification.Hosts.RelayRow27
import Maths.SixSpeciesClassification.Hosts.RelayRow28
import Maths.SixSpeciesClassification.Hosts.RelayRow29
import Maths.SixSpeciesClassification.Hosts.RelayRow30
import Maths.SixSpeciesClassification.Hosts.RelayRow31
import Maths.SixSpeciesClassification.Hosts.RelayRow32
import Maths.SixSpeciesClassification.Hosts.RelayRow33
import Maths.SixSpeciesClassification.Hosts.RelayRow34
import Maths.SixSpeciesClassification.Hosts.RelayRow35
import Maths.SixSpeciesClassification.Hosts.RelayRow36
import Maths.SixSpeciesClassification.Hosts.RelayRow37
import Maths.SixSpeciesClassification.Hosts.RelayRow38
import Maths.SixSpeciesClassification.Hosts.RelayRow39
import Maths.SixSpeciesClassification.Hosts.RelayRow40

/-! One host implication covering the entire relay block in the locked 49-row catalogue. -/
namespace RelayHosts
open Maths.Counterexample Maths.SixSpeciesClassification
open RelayChain.Obstructions (Admissible Embeds)
noncomputable section

def packets : Fin 37 → { F : Packet // F.Valid } :=
  ![⟨RelayRow04.data, RelayRow04.checked⟩,
    ⟨RelayRow05.data, RelayRow05.checked⟩,
    ⟨RelayRow06.data, RelayRow06.checked⟩,
    ⟨RelayRow07.data, RelayRow07.checked⟩,
    ⟨RelayRow08.data, RelayRow08.checked⟩,
    ⟨RelayRow09.data, RelayRow09.checked⟩,
    ⟨RelayRow10.data, RelayRow10.checked⟩,
    ⟨RelayRow11.data, RelayRow11.checked⟩,
    ⟨RelayRow12.data, RelayRow12.checked⟩,
    ⟨RelayRow13.data, RelayRow13.checked⟩,
    ⟨RelayRow14.data, RelayRow14.checked⟩,
    ⟨RelayRow15.data, RelayRow15.checked⟩,
    ⟨RelayRow16.data, RelayRow16.checked⟩,
    ⟨RelayRow17.data, RelayRow17.checked⟩,
    ⟨RelayRow18.data, RelayRow18.checked⟩,
    ⟨RelayRow19.data, RelayRow19.checked⟩,
    ⟨RelayRow20.data, RelayRow20.checked⟩,
    ⟨RelayRow21.data, RelayRow21.checked⟩,
    ⟨RelayRow22.data, RelayRow22.checked⟩,
    ⟨RelayRow23.data, RelayRow23.checked⟩,
    ⟨RelayRow24.data, RelayRow24.checked⟩,
    ⟨RelayRow25.data, RelayRow25.checked⟩,
    ⟨RelayRow26.data, RelayRow26.checked⟩,
    ⟨RelayRow27.data, RelayRow27.checked⟩,
    ⟨RelayRow28.data, RelayRow28.checked⟩,
    ⟨RelayRow29.data, RelayRow29.checked⟩,
    ⟨RelayRow30.data, RelayRow30.checked⟩,
    ⟨RelayRow31.data, RelayRow31.checked⟩,
    ⟨RelayRow32.data, RelayRow32.checked⟩,
    ⟨RelayRow33.data, RelayRow33.checked⟩,
    ⟨RelayRow34.data, RelayRow34.checked⟩,
    ⟨RelayRow35.data, RelayRow35.checked⟩,
    ⟨RelayRow36.data, RelayRow36.checked⟩,
    ⟨RelayRow37.data, RelayRow37.checked⟩,
    ⟨RelayRow38.data, RelayRow38.checked⟩,
    ⟨RelayRow39.data, RelayRow39.checked⟩,
    ⟨RelayRow40.data, RelayRow40.checked⟩]

def relaySeed (i : Fin 37) : Seed :=
  catalogue[4 + i.val]'(by have := catalogue_checked.1; omega)

def relayLabel (s : Seed) : Bool :=
  ["M1-", "M2-", "M3-", "M4-"].any fun tag => (String.ofList s.name).startsWith tag

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem relay_catalogue : ∀ s ∈ catalogue, relayLabel s = true ↔ ∃ i : Fin 37, s = relaySeed i := by
  decide +kernel

theorem catalogue_indices (i : Fin 37) : (packets i).val.index.val = 4 + i.val := by
  revert i
  decide +kernel

private theorem seed_eq (i : Fin 37) : (packets i).val.seed = relaySeed i := by
  simp only [Packet.seed, relaySeed, catalogue_indices]

private theorem positive_equilibrium {F : Packet} (ok : F.Valid) :
    (∀ i, 0 < F.face 63 i) ∧ ∀ i, perCapita F.A F.r (F.face 63) i = 0 :=
  ⟨fun i => Rat.cast_pos.mpr (ok.equilibrium i).1, fun i => by
    rw [face_rates, (ok.equilibrium i).2, Rat.cast_zero]⟩

theorem relay_seed_failure (i : Fin 37) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent (fun a b : Fin 6 => ((relaySeed i).integerEntry a b : ℝ)) := by
  rw [← seed_eq i]
  let F := (packets i).val
  have ok := (packets i).property
  apply SupportCharts.aligned_failure (F.witness ok) (F.face 63) (positive_equilibrium ok)
  intro a b
  change ((F.interaction a b : ℝ) < 0 → (F.seed.integerEntry a b : ℝ) < 0) ∧
    (0 < (F.interaction a b : ℝ) → 0 < (F.seed.integerEntry a b : ℝ))
  constructor
  · intro h
    exact_mod_cast (ok.catalogueRow.2.2 a b).1.mp (by exact_mod_cast h)
  · intro h
    exact_mod_cast (ok.catalogueRow.2.2 a b).2.mp (by exact_mod_cast h)

theorem relay_host_failure (i : Fin 37) {H : Interaction} (hn : ∀ j, H j j < 0)
    (ha : Admissible (graph H hn)) (copy : Embeds (relaySeed i).graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  let F := (packets i).val
  have ok := (packets i).property
  rw [← seed_eq i] at copy
  apply SupportCharts.host_failure (F.witness ok) (F.face 63) (positive_equilibrium ok)
    F.seed ok.catalogueRow.2.1 _ hn ha copy
  intro a b
  change ((F.interaction a b : ℝ) < 0 → F.seed.integerEntry a b < 0) ∧
    (0 < (F.interaction a b : ℝ) → 0 < F.seed.integerEntry a b)
  exact ⟨fun h => (ok.catalogueRow.2.2 a b).1.mp (by exact_mod_cast h),
    fun h => (ok.catalogueRow.2.2 a b).2.mp (by exact_mod_cast h)⟩

theorem contains_relay_failure {H : Interaction} (hn : ∀ j, H j j < 0)
    (ha : Admissible (graph H hn)) (copy : ∃ i : Fin 37, Embeds (relaySeed i).graph (graph H hn)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨i,hi⟩ := copy
  exact relay_host_failure i hn ha hi

theorem named_relay_host_failure {s : Seed} (listed : s ∈ catalogue) (label : relayLabel s = true)
    {H : Interaction} (hn : ∀ j, H j j < 0) (ha : Admissible (graph H hn))
    (copy : Embeds s.graph (graph H hn)) : ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  obtain ⟨i,rfl⟩ := (relay_catalogue s listed).mp label
  exact relay_host_failure i hn ha copy

#print axioms catalogue_indices
#print axioms relay_catalogue
#print axioms relay_seed_failure
#print axioms relay_host_failure
#print axioms contains_relay_failure
#print axioms named_relay_host_failure
end
end RelayHosts
