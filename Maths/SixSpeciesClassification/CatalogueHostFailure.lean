import Maths.SixSpeciesClassification.ClassificationObligations
import Maths.SixSpeciesClassification.Hosts.MotifHostTheorems
import Maths.SixSpeciesClassification.Hosts.RelayHostTheorems
import Maths.SixSpeciesClassification.Hosts.CycleHostTheorems
import Maths.SixSpeciesClassification.Hosts.SchurHostTheorems
import Maths.SixSpeciesClassification.Hosts.FourHostTheorems
import Maths.SixSpeciesClassification.Hosts.C1AllHosts
import Maths.SixSpeciesClassification.Hosts.B1Hosts

namespace Maths.SixSpeciesClassification

/-- Every row in the paper's signed catalogue is covered by one of the host
theorems. The named cases compare the full seeds, including their signed rows. -/
private theorem catalogue_cases : ∀ s ∈ catalogue,
    s.rows.length = 5 ∨ RelayHosts.relayLabel s = true ∨
    s = CycleHosts.Family.N1.seed ∨ s = CycleHosts.Family.N2.seed ∨
    s = SchurHosts.T1seed ∨ s = SchurHosts.T2seed ∨
    s = FourHosts.Family.F1.seed ∨ s = FourHosts.Family.F2.seed ∨
    s = MotifHosts.c1 ∨ s = B1Localization.B1seed := by
  decide +kernel

/-- Every admissible six-species host containing any listed obstruction
fails the shared definition of qualitative permanence. -/
theorem obstruction_host_failure : ObstructionHostFailure := by
  intro H hn ha s listed copy
  rcases catalogue_cases s listed with five | relay | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MotifHosts.five_species_host_failure listed five hn ha copy
  · exact RelayHosts.named_relay_host_failure listed relay hn ha copy
  · exact CycleHosts.N1_host_failure hn ha copy
  · exact CycleHosts.N2_host_failure hn ha copy
  · exact SchurHosts.T1_host_failure hn ha copy
  · exact SchurHosts.T2_host_failure hn ha copy
  · exact FourHosts.F1_host_failure hn ha copy
  · exact FourHosts.F2_host_failure hn ha copy
  · exact C1Hosts.c1_host_failure hn ha copy
  · exact B1Localization.B1_host_failure hn ha copy

/-- The remaining inputs to the full six-species classification are the
necessity of the cycle condition and sufficiency of the signed criterion. -/
theorem classification_of_cycle_necessity_and_sufficiency
    (hks : HKSCycleNecessity) (positive : CriterionSuffices) : Classification :=
  classification_of_obligations hks obstruction_host_failure positive

#print axioms obstruction_host_failure
#print axioms classification_of_cycle_necessity_and_sufficiency
end Maths.SixSpeciesClassification
