import Maths.SixSpeciesClassification.CondensedReturnIndex
import Maths.SixSpeciesClassification.GroupedRows.Row14A528C20NA120020Facet
import Maths.SixSpeciesClassification.GroupedRows.Row14A528C20NA120020Return
import Maths.SixSpeciesClassification.GroupedRows.Row1CA528420N140408400Facet
import Maths.SixSpeciesClassification.GroupedRows.Row1CA528420N140408400Return
import Maths.SixSpeciesClassification.GroupedRows.Row389528C10N380408010Facet
import Maths.SixSpeciesClassification.GroupedRows.Row389528C10N380408010Return
import Maths.SixSpeciesClassification.GroupedRows.Row4EC198220N44C008200Facet
import Maths.SixSpeciesClassification.GroupedRows.Row4EC198220N44C008200Return
import Maths.SixSpeciesClassification.GroupedRows.Row5AC158A08N58C008008Facet
import Maths.SixSpeciesClassification.GroupedRows.Row5AC158A08N58C008008Return
import Maths.SixSpeciesClassification.GroupedRows.Row5CC4B0220N548010200Facet
import Maths.SixSpeciesClassification.GroupedRows.Row5CC4B0220N548010200Return
import Maths.SixSpeciesClassification.GroupedRows.Row5EC198220N54C008200Facet
import Maths.SixSpeciesClassification.GroupedRows.Row5EC198220N54C008200Return
import Maths.SixSpeciesClassification.GroupedRows.Row7058B0610N500890010Facet
import Maths.SixSpeciesClassification.GroupedRows.Row7058B0610N500890010Return

namespace Maths.SixSpeciesClassification.GroupedRows
open CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x14a528c20,0xa120020),Row14A528C20NA120020.records⟩,
    ⟨(0x1ca528420,0x140408400),Row1CA528420N140408400.records⟩,
    ⟨(0x389528c10,0x380408010),Row389528C10N380408010.records⟩,
    ⟨(0x4ec198220,0x44c008200),Row4EC198220N44C008200.records⟩,
    ⟨(0x5ac158a08,0x58c008008),Row5AC158A08N58C008008.records⟩,
    ⟨(0x5cc4b0220,0x548010200),Row5CC4B0220N548010200.records⟩,
    ⟨(0x5ec198220,0x54c008200),Row5EC198220N54C008200.records⟩,
    ⟨(0x7058b0610,0x500890010),Row7058B0610N500890010.records⟩ ]

theorem inventory :
    (entries.map Entry.key).length = 8 ∧ (entries.map Entry.key).Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 32 ∧
    entries.all Entry.valid = true := by decide +kernel

theorem separated : ∀ e ∈ entries, ∀ d ∈ e.records, ∀ t ∈ e.records,
    d.high &&& t.low = 0 → t.high &&& d.low = 0 →
      d.scope = t.scope ∧ d.high = t.high ∧ d.low = t.low := by
  decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons Row14A528C20NA120020.excludes_cycle Row14A528C20NA120020.cycles
    (CondensedCatalogue.Verified.cons Row1CA528420N140408400.excludes_cycle Row1CA528420N140408400.cycles
    (CondensedCatalogue.Verified.cons Row389528C10N380408010.excludes_cycle Row389528C10N380408010.cycles
    (CondensedCatalogue.Verified.cons Row4EC198220N44C008200.excludes_cycle Row4EC198220N44C008200.cycles
    (CondensedCatalogue.Verified.cons Row5AC158A08N58C008008.excludes_cycle Row5AC158A08N58C008008.cycles
    (CondensedCatalogue.Verified.cons Row5CC4B0220N548010200.excludes_cycle Row5CC4B0220N548010200.cycles
    (CondensedCatalogue.Verified.cons Row5EC198220N54C008200.excludes_cycle Row5EC198220N54C008200.cycles
    (CondensedCatalogue.Verified.cons Row7058B0610N500890010.excludes_cycle Row7058B0610N500890010.cycles
    CondensedCatalogue.Verified.nil))))))))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons Row14A528C20NA120020.covered
    (CondensedReturns.Verified.cons Row1CA528420N140408400.covered
    (CondensedReturns.Verified.cons Row389528C10N380408010.covered
    (CondensedReturns.Verified.cons Row4EC198220N44C008200.covered
    (CondensedReturns.Verified.cons Row5AC158A08N58C008008.covered
    (CondensedReturns.Verified.cons Row5CC4B0220N548010200.covered
    (CondensedReturns.Verified.cons Row5EC198220N54C008200.covered
    (CondensedReturns.Verified.cons Row7058B0610N500890010.covered
    CondensedReturns.Verified.nil))))))))

end Maths.SixSpeciesClassification.GroupedRows
