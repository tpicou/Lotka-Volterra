import Maths.SixSpeciesClassification.CondensedReturnIndex
import Maths.SixSpeciesClassification.OrderedPairCoverage.Row7238B0210N221020200Facet
import Maths.SixSpeciesClassification.OrderedPairCoverage.Row7238B0210N221020200Return
import Maths.SixSpeciesClassification.OrderedPairCoverage.Row7638B0210N221020200Facet
import Maths.SixSpeciesClassification.OrderedPairCoverage.Row7638B0210N221020200Return

namespace Maths.SixSpeciesClassification.OrderedPairCoverage
open CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x7238b0210,0x221020200),Row7238B0210N221020200.records⟩,
    ⟨(0x7638b0210,0x221020200),Row7638B0210N221020200.records⟩ ]

theorem inventory :
    (entries.map Entry.key).length = 2 ∧ (entries.map Entry.key).Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 38 ∧
    entries.all Entry.valid = true := by decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons Row7238B0210N221020200.excludes_cycle Row7238B0210N221020200.cycles
    (CondensedCatalogue.Verified.cons Row7638B0210N221020200.excludes_cycle Row7638B0210N221020200.cycles
    CondensedCatalogue.Verified.nil))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons Row7238B0210N221020200.covered
    (CondensedReturns.Verified.cons Row7638B0210N221020200.covered
    CondensedReturns.Verified.nil))

end Maths.SixSpeciesClassification.OrderedPairCoverage
