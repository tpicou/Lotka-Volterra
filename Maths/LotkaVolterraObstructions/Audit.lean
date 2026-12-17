import Maths.LotkaVolterraObstructions.CycleAttractor
import Maths.LotkaVolterraObstructions.OutgoingClassification
import Maths.LotkaVolterraObstructions.StrongHosts
import Maths.LotkaVolterraObstructions.PermanenceContract
import Maths.LotkaVolterraObstructions.FaceEndpoints
import Maths.LotkaVolterraObstructions.BackwardLimit
import Lean.Util.CollectAxioms

/-! Audit every declaration by its module of origin, including private proofs
and generated declarations. The replay script checks that the list covers
every local source apart from this audit command itself. -/
open Lean Elab Command in
elab "#audit_relay_modules " ids:ident+ : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let expected := ids.map (·.getId)
  let mut covered : NameSet := {}
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for (name, info) in env.constants.toList do
    let origin := env.getModuleIdxFor? name |>.bind (env.header.modules[·]?) |>.map (·.module)
    if let some m := origin then
      if expected.contains m then
        covered := covered.insert m
        let used ← Lean.collectAxioms name
        for ax in used do
          unless allowed.contains ax do throwError "unexpected axiom {ax} in {name} (module {m})"
        decls := decls + 1
        if info.isTheorem then proofs := proofs + 1
  for m in expected do
    unless covered.contains m do throwError "no declarations found from {m}"
  logInfo m!"AUDIT PASSED: {expected.size} modules, {decls} declarations, {proofs} theorem declarations."

#audit_relay_modules Maths.LotkaVolterra.Permanence Maths.LotkaVolterra.ForwardSolutions Maths.LotkaVolterraObstructions.PermanenceContract Maths.LotkaVolterraObstructions.AttractorTransfer Maths.LotkaVolterraObstructions.BackwardLimit Maths.LotkaVolterraObstructions.Barriers Maths.LotkaVolterraObstructions.BoundaryAttraction Maths.LotkaVolterraObstructions.BoundaryFacet Maths.LotkaVolterraObstructions.BoundaryMeasures Maths.LotkaVolterraObstructions.BoundarySupports Maths.LotkaVolterraObstructions.BoundaryWindow Maths.LotkaVolterraObstructions.BoxFlow Maths.LotkaVolterraObstructions.Branch Maths.LotkaVolterraObstructions.BranchOrbit Maths.LotkaVolterraObstructions.BranchUniqueness Maths.LotkaVolterraObstructions.BrokenOrder Maths.LotkaVolterraObstructions.CaptureFlow Maths.LotkaVolterraObstructions.Connections Maths.LotkaVolterraObstructions.Cycle Maths.LotkaVolterraObstructions.CycleAttractor Maths.LotkaVolterraObstructions.CycleBoundaryBinding Maths.LotkaVolterraObstructions.CyclePoints Maths.LotkaVolterraObstructions.CyclePropagation Maths.LotkaVolterraObstructions.CycleSet Maths.LotkaVolterraObstructions.CycleTransfer Maths.LotkaVolterraObstructions.FaceEndpoints Maths.LotkaVolterraObstructions.Family Maths.LotkaVolterraObstructions.FamilyFlow Maths.LotkaVolterraObstructions.FirstExit Maths.LotkaVolterraObstructions.Forest Maths.LotkaVolterraObstructions.HardEndpoint Maths.LotkaVolterraObstructions.HardFace Maths.LotkaVolterraObstructions.HardFaceCore Maths.LotkaVolterraObstructions.LogisticLimit Maths.SixSpeciesClassification.InvariantAverage Maths.SixSpeciesClassification.InvariantPhysicalMeans Maths.SixSpeciesClassification.InvariantSupportPartition Maths.SixSpeciesClassification.PopulationSupport Maths.SixSpeciesClassification.ResidentMean Maths.SixSpeciesClassification.ResidentMeanAE Maths.SixSpeciesClassification.ResidentMeanBridge Maths.SixSpeciesClassification.TerminalTrap Maths.LotkaVolterraObstructions.NodeCapture Maths.LotkaVolterraObstructions.NodeDynamics Maths.LotkaVolterraObstructions.NodeRigidity Maths.LotkaVolterraObstructions.NodeWeights Maths.LotkaVolterraObstructions.Obstructions Maths.LotkaVolterraObstructions.OutgoingClassification Maths.LotkaVolterraObstructions.Positive Maths.LotkaVolterraObstructions.ProtectedRegion Maths.LotkaVolterraObstructions.RegionBox Maths.LotkaVolterraObstructions.RelayChain Maths.LotkaVolterraObstructions.RelayLimits Maths.LotkaVolterraObstructions.RepellerAlgebra Maths.LotkaVolterraObstructions.ResidentRigidity Maths.LotkaVolterraObstructions.Semiflow Maths.LotkaVolterraObstructions.StrongHosts Maths.LotkaVolterraObstructions.Theorem Maths.LotkaVolterraObstructions.ThreeCore Maths.LotkaVolterraObstructions.Transverse Maths.LotkaVolterraObstructions.Trapping
