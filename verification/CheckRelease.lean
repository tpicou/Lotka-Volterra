import Maths.SixSpeciesClassification.Hybrid.FinalAssembly

open Maths.Counterexample Maths.SixSpeciesClassification
open Maths.SixSpeciesClassification.Hybrid
open Maths.SixSpeciesClassification.Hybrid.Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

example : Classification := FinalAssembly.classification
example : CriterionSuffices := FinalAssembly.criterion_suffices
example : ObstructionHostFailure := obstruction_host_failure
example : HKSCycleNecessity := HKS.cycle_necessity
example : Templates.Required := FinalAssembly.required
example : Points.Required := ProgressTemplates.points_required

example : CertificateOrbits.keys.length = 680 ∧ CertificateOrbits.keys.Nodup :=
  ⟨Combined680.classes.1, Combined680.classes.2.1⟩

example (A : Interaction)
    (member : ∃ k ∈ CertificateOrbits.keys, ∃ σ,
      CondensedFacetTransport.Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  Combined680.end_to_end A member

#print axioms FinalAssembly.classification
#print axioms FinalAssembly.edge_deletion
#print axioms obstruction_host_failure
#print axioms HKS.cycle_necessity
#print axioms Combined680.classes
#print axioms ProgressTemplates.points_required
#print axioms FinalAssembly.required
