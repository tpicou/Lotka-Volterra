import Maths.SixSpeciesClassification.CondensedReturnIndex
import Maths.SixSpeciesClassification.FourGainCoverage.Row7A39A1104N3A2000004Facet
import Maths.SixSpeciesClassification.FourGainCoverage.Row7A39A1104N3A2000004Return
import Maths.SixSpeciesClassification.FourGainCoverage.Row663918C20N440900400Facet
import Maths.SixSpeciesClassification.FourGainCoverage.Row663918C20N440900400Return

namespace Maths.SixSpeciesClassification.FourGainCoverage
open CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x7a39a1104,0x3a2000004),Row7A39A1104N3A2000004.records⟩,
    ⟨(0x663918c20,0x440900400),Row663918C20N440900400.records⟩ ]

theorem inventory :
    (entries.map Entry.key).length = 2 ∧ (entries.map Entry.key).Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 10 ∧
    entries.all Entry.valid = true := by decide +kernel

theorem separated : ∀ e ∈ entries, ∀ d ∈ e.records, ∀ t ∈ e.records,
    d.high &&& t.low = 0 → t.high &&& d.low = 0 →
      d.scope = t.scope ∧ d.high = t.high ∧ d.low = t.low := by
  decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons Row7A39A1104N3A2000004.excludes_cycle Row7A39A1104N3A2000004.cycles
    (CondensedCatalogue.Verified.cons Row663918C20N440900400.excludes_cycle Row663918C20N440900400.cycles
    CondensedCatalogue.Verified.nil))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons Row7A39A1104N3A2000004.covered
    (CondensedReturns.Verified.cons Row663918C20N440900400.covered
    CondensedReturns.Verified.nil))

end Maths.SixSpeciesClassification.FourGainCoverage
