import Maths.SixSpeciesClassification.CondensedReturnIndex
import Maths.SixSpeciesClassification.PentagonCoverage.Row2ECC22148N2C8002000Facet
import Maths.SixSpeciesClassification.PentagonCoverage.Row2ECC22148N2C8002000Return
import Maths.SixSpeciesClassification.PentagonCoverage.Row4E5509A20N65100800Facet
import Maths.SixSpeciesClassification.PentagonCoverage.Row4E5509A20N65100800Return
import Maths.SixSpeciesClassification.PentagonCoverage.Row562909610N540100400Facet
import Maths.SixSpeciesClassification.PentagonCoverage.Row562909610N540100400Return
import Maths.SixSpeciesClassification.PentagonCoverage.Row663D12160N63802000Facet
import Maths.SixSpeciesClassification.PentagonCoverage.Row663D12160N63802000Return
import Maths.SixSpeciesClassification.PentagonCoverage.Row6A5509A20N25100800Facet
import Maths.SixSpeciesClassification.PentagonCoverage.Row6A5509A20N25100800Return
import Maths.SixSpeciesClassification.PentagonCoverage.Row6E5509A20N65100800Facet
import Maths.SixSpeciesClassification.PentagonCoverage.Row6E5509A20N65100800Return
import Maths.SixSpeciesClassification.PentagonCoverage.Row723D12160N23802000Facet
import Maths.SixSpeciesClassification.PentagonCoverage.Row723D12160N23802000Return
import Maths.SixSpeciesClassification.PentagonCoverage.Row763D12160N63802000Facet
import Maths.SixSpeciesClassification.PentagonCoverage.Row763D12160N63802000Return

namespace Maths.SixSpeciesClassification.PentagonCoverage
open CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x2ecc22148,0x2c8002000),Row2ECC22148N2C8002000.records⟩,
    ⟨(0x4e5509a20,0x65100800),Row4E5509A20N65100800.records⟩,
    ⟨(0x562909610,0x540100400),Row562909610N540100400.records⟩,
    ⟨(0x663d12160,0x63802000),Row663D12160N63802000.records⟩,
    ⟨(0x6a5509a20,0x25100800),Row6A5509A20N25100800.records⟩,
    ⟨(0x6e5509a20,0x65100800),Row6E5509A20N65100800.records⟩,
    ⟨(0x723d12160,0x23802000),Row723D12160N23802000.records⟩,
    ⟨(0x763d12160,0x63802000),Row763D12160N63802000.records⟩ ]

theorem inventory :
    (entries.map Entry.key).length = 8 ∧ (entries.map Entry.key).Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 67 ∧
    entries.all Entry.valid = true := by decide +kernel

theorem separated : ∀ e ∈ entries, ∀ d ∈ e.records, ∀ t ∈ e.records,
    d.high &&& t.low = 0 → t.high &&& d.low = 0 →
      d.scope = t.scope ∧ d.high = t.high ∧ d.low = t.low := by
  decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons Row2ECC22148N2C8002000.excludes_cycle Row2ECC22148N2C8002000.cycles
    (CondensedCatalogue.Verified.cons Row4E5509A20N65100800.excludes_cycle Row4E5509A20N65100800.cycles
    (CondensedCatalogue.Verified.cons Row562909610N540100400.excludes_cycle Row562909610N540100400.cycles
    (CondensedCatalogue.Verified.cons Row663D12160N63802000.excludes_cycle Row663D12160N63802000.cycles
    (CondensedCatalogue.Verified.cons Row6A5509A20N25100800.excludes_cycle Row6A5509A20N25100800.cycles
    (CondensedCatalogue.Verified.cons Row6E5509A20N65100800.excludes_cycle Row6E5509A20N65100800.cycles
    (CondensedCatalogue.Verified.cons Row723D12160N23802000.excludes_cycle Row723D12160N23802000.cycles
    (CondensedCatalogue.Verified.cons Row763D12160N63802000.excludes_cycle Row763D12160N63802000.cycles
    CondensedCatalogue.Verified.nil))))))))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons Row2ECC22148N2C8002000.covered
    (CondensedReturns.Verified.cons Row4E5509A20N65100800.covered
    (CondensedReturns.Verified.cons Row562909610N540100400.covered
    (CondensedReturns.Verified.cons Row663D12160N63802000.covered
    (CondensedReturns.Verified.cons Row6A5509A20N25100800.covered
    (CondensedReturns.Verified.cons Row6E5509A20N65100800.covered
    (CondensedReturns.Verified.cons Row723D12160N23802000.covered
    (CondensedReturns.Verified.cons Row763D12160N63802000.covered
    CondensedReturns.Verified.nil))))))))

end Maths.SixSpeciesClassification.PentagonCoverage
