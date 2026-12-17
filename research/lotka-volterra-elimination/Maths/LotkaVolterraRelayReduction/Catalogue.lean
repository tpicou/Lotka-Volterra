import Maths.LotkaVolterraRelayReduction.Catalogue.Sample2088412
import Maths.LotkaVolterraRelayReduction.Catalogue.Sample6289001
import Maths.LotkaVolterraRelayReduction.Catalogue.Sample8306138
import Maths.LotkaVolterraRelayReduction.Catalogue.Sample10460748
import Maths.LotkaVolterraRelayReduction.Catalogue.Sample10723052
import Maths.LotkaVolterraRelayReduction.Catalogue.SampleN1
import Maths.LotkaVolterraRelayReduction.Catalogue.SampleN2

namespace Maths.LotkaVolterraRelayReduction.Catalogue
open CertifiedCycle

/-- The seven six-to-five-species tests, indexed in the order of the original
and pruned witness manifests. Species indices in the Lean tables start at zero. -/
structure CatalogueDeletion where
  source : Packet 6 5 5
  reduced : Packet 5 4 5
  before : Geometry 6 5
  after : Geometry 5 5
  pivot : Fin 6
  keep : Fin 5 → Fin 6

def CatalogueDeletion.Verified (d : CatalogueDeletion) :=
  SchurMatch d.source d.reduced d.pivot d.keep ∧
    d.before.Conclusion d.source ∧ d.after.Conclusion d.reduced

def catalogueModel : Fin 7 → CatalogueDeletion :=
  ![⟨Sample2088412.sourceCycle,Sample2088412.reducedCycle,Sample2088412.sourceGeometry,Sample2088412.reducedGeometry,Sample2088412.pivot,Sample2088412.keep⟩,
    ⟨Sample6289001.sourceCycle,Sample6289001.reducedCycle,Sample6289001.sourceGeometry,Sample6289001.reducedGeometry,Sample6289001.pivot,Sample6289001.keep⟩,
    ⟨Sample8306138.sourceCycle,Sample8306138.reducedCycle,Sample8306138.sourceGeometry,Sample8306138.reducedGeometry,Sample8306138.pivot,Sample8306138.keep⟩,
    ⟨Sample10460748.sourceCycle,Sample10460748.reducedCycle,Sample10460748.sourceGeometry,Sample10460748.reducedGeometry,Sample10460748.pivot,Sample10460748.keep⟩,
    ⟨Sample10723052.sourceCycle,Sample10723052.reducedCycle,Sample10723052.sourceGeometry,Sample10723052.reducedGeometry,Sample10723052.pivot,Sample10723052.keep⟩,
    ⟨SampleN1.sourceCycle,SampleN1.reducedCycle,SampleN1.sourceGeometry,SampleN1.reducedGeometry,SampleN1.pivot,SampleN1.keep⟩,
    ⟨SampleN2.sourceCycle,SampleN2.reducedCycle,SampleN2.sourceGeometry,SampleN2.reducedGeometry,SampleN2.pivot,SampleN2.keep⟩]

theorem all_seven (i : Fin 7) : (catalogueModel i).Verified := by
  fin_cases i
  · exact Sample2088412.elimination
  · exact Sample6289001.elimination
  · exact Sample8306138.elimination
  · exact Sample10460748.elimination
  · exact Sample10723052.elimination
  · exact SampleN1.elimination
  · exact SampleN2.elimination

end Maths.LotkaVolterraRelayReduction.Catalogue
