import Maths.SixSpeciesClassification.Hosts.RelayCertificate

/-! The original five-species motifs with an independent unit logistic sixth species. -/
namespace MotifHosts
open RelayHosts SupportCharts Maths.SixSpeciesClassification
abbrev motifRow (F : Packet) : Prop :=
  F.seed.name = F.label.toList ∧ F.seed.rows.length = 5 ∧
  (∀ i j : Species, (F.interaction i j < 0 ↔ F.seed.integerEntry i j < 0) ∧
    (0 < F.interaction i j ↔ 0 < F.seed.integerEntry i j)) ∧
  (∀ i : Fin 5, F.interaction i.castSucc 5 = 0 ∧ F.interaction 5 i.castSucc = 0) ∧
  F.interaction 5 5 = -1 ∧ F.intrinsic 5 = 1
end MotifHosts
