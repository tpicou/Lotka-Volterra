import Maths.LotkaVolterraSurvivingWeights.SchurSynthesisExamples

open Maths.LotkaVolterraRelayReduction
open BoundaryWeightSearch BoundaryWeightSearch.Examples

private def describe {n : ℕ} (answer : Model.Verdict n) : String :=
  match answer with
  | .zeroPivot => "zero pivot"
  | .impossible => "no common weights"
  | .found q => s!"{List.ofFn q}"

-- Labels below are the original one-based catalogue species labels.
#eval do
  for (p,v) in face.searchAll Catalogue.Sample2088412.source1.target do
    IO.println s!"2088412, first connecting face, delete species {(Catalogue.Sample2088412.source1Order p).val+1}: {describe v}"
  IO.println s!"Singular-support control: {describe (lineModel.search target 2)}"
