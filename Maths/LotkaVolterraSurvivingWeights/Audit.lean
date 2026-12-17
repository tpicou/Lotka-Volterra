import Maths.LotkaVolterraSurvivingWeights.SchurSynthesisExamples
import Maths.LotkaVolterraSurvivingWeights.PermanenceContract
import Lean.Util.CollectAxioms

/-! Audit the transitive project imports of the fifth paper, including private declarations. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : NameSet := {}
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for (n, info) in env.constants.toList do
    let origin := (env.getModuleIdxFor? n).bind (env.header.modules[·]?) |>.map (·.module)
    if let some m := origin then
      if `Maths |>.isPrefixOf m then
        modules := modules.insert m
        for ax in ← Lean.collectAxioms n do
          unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n} ({m})"
        decls := decls + 1
        if info.isTheorem then proofs := proofs + 1
  for m in [`Maths.LotkaVolterra.Permanence,
            `Maths.LotkaVolterra.ForwardSolutions,
            `Maths.LotkaVolterraSurvivingWeights.PermanenceContract,
            `Maths.LotkaVolterraSurvivingWeights.SchurWeights,
            `Maths.LotkaVolterraSurvivingWeights.SchurWeightLP,
            `Maths.LotkaVolterraSurvivingWeights.JansenPermanence,
            `Maths.LotkaVolterraSurvivingWeights.CatalogueWeightCounterexample,
            `Maths.LotkaVolterraSurvivingWeights.RationalConeSearch,
            `Maths.LotkaVolterraSurvivingWeights.RationalWeightSolver,
            `Maths.LotkaVolterraSurvivingWeights.RationalBoundarySlice,
            `Maths.LotkaVolterraSurvivingWeights.BoundaryWeightSearch,
            `Maths.LotkaVolterraSurvivingWeights.SchurWeightSynthesis,
            `Maths.LotkaVolterraSurvivingWeights.SchurSynthesisExamples,
            `Maths.LotkaVolterraRelayReduction.CatalogueWeights,
            `Maths.LotkaVolterraRelayReduction.LiftCycle,
            `Maths.LotkaVolterraRelayReduction.CertifiedBasin,
            `Maths.SixSpeciesClassification.InvariantPhysicalMeans,
            `Maths.LotkaVolterraObstructions.BoxFlow] do
    unless modules.contains m do throwError "Missing proof dependency {m}"
  logInfo m!"Fifth paper axiom audit passed for {modules.toList.length} modules, {decls} declarations and {proofs} theorems."
