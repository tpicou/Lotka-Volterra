import Maths.LotkaVolterraRelayReduction.Catalogue
import Maths.LotkaVolterraRelayReduction.LiftCycle
import Maths.LotkaVolterraRelayReduction.LiftBounds

/-! Rational dual rows and origin witnesses for the seven nonnegative-lift verdicts. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue
open NonnegativeLift
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Sample2088412
def liftSlot : Fin 5 → Fin 5 := ![0,0,0,0,0]

theorem lift_labels : ∀ a, (sourceCycle.face a).order (liftSlot a) = pivot := by decide +kernel

theorem lift_fails : ¬ AllLifts sourceCycle reducedCycle liftSlot := by
  intro h
  apply fails_at_origin (sourceCycle.face 0).data (liftSlot 0)
    (reducedCycle.face 0).data.loser (by decide +kernel) (by decide +kernel) (h 0)

end Sample2088412

namespace Sample6289001
def liftSlot : Fin 5 → Fin 5 := ![0,0,0,0,0]

theorem lift_labels : ∀ a, (sourceCycle.face a).order (liftSlot a) = pivot := by decide +kernel

theorem lift_fails : ¬ AllLifts sourceCycle reducedCycle liftSlot := by
  intro h
  apply fails_at_origin (sourceCycle.face 0).data (liftSlot 0)
    (reducedCycle.face 0).data.loser (by decide +kernel) (by decide +kernel) (h 0)

end Sample6289001

namespace Sample8306138
def liftSlot : Fin 5 → Fin 5 := ![2,2,2,3,3]

theorem lift_labels : ∀ a, (sourceCycle.face a).order (liftSlot a) = pivot := by decide +kernel

private def rows0 : Array (Bound 4) := #[
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨2,![(64/1025),0,(-1/1025),0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨2,![(64/1025),0,(-1/1025),0,0]⟩,
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨2,![0,0,(-1/4097),0,(64/4097)]⟩,
  ⟨0,![(-4097/6145),0,(-16/6145),0,(1024/6145)]⟩,
  ⟨2,![0,(-2048/5121),(-1025/5121),0,(64/5121)]⟩,
  ⟨2,![(7296/117305),(-2048/1055745),(-205/211149),0,(64/1055745)]⟩,
  ⟨2,![0,0,(-1/4097),0,(64/4097)]⟩,
  ⟨0,![(-4097/6145),0,(-16/6145),0,(1024/6145)]⟩,
  ⟨3,![0,(16900/140321),(7168/140321),(-5121/140321),(112/140321)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows1 : Array (Bound 4) := #[
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨2,![(64/1025),0,(-1/1025),0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨2,![(64/1025),0,(-1/1025),0,0]⟩,
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨1,![0,-1,0,0,-32]⟩,
  ⟨1,![0,-1,0,0,-32]⟩,
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨2,![(64/1025),0,(-1/1025),0,0]⟩,
  ⟨4,![0,(256/9249),0,(-8/9249),(-1025/9249)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows2 : Array (Bound 4) := #[
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨2,![0,(64/4097),(-1/4097),0,0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨2,![0,0,-1,0,0]⟩,
  ⟨2,![0,(64/4097),(-1/4097),0,0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨2,![0,0,(-1/1025),0,(64/1025)]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨4,![0,(1024/6145),(-16/6145),0,(-4097/6145)]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨2,![0,0,(-1/1025),0,(64/1025)]⟩,
  ⟨2,![0,0,(-1/1025),0,(64/1025)]⟩,
  ⟨4,![0,(1024/6145),(-16/6145),0,(-4097/6145)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows3 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨0,![-1,-32,0,0,0]⟩,
  ⟨3,![0,0,(64/4097),(-1/4097),0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨3,![0,(-2048/5121),(64/5121),(-1025/5121),0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨1,![(256/9249),(-1025/9249),0,0,(-8/9249)]⟩,
  ⟨3,![0,0,(64/4097),(-1/4097),0]⟩,
  ⟨3,![0,0,(64/4097),(-1/4097),0]⟩,
  ⟨4,![0,(16900/140321),(112/140321),(7168/140321),(-5121/140321)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows4 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(64/1025),0,0,(-1/1025),0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨3,![0,0,(64/4097),(-1/4097),0]⟩,
  ⟨0,![(-4097/6145),0,(1024/6145),(-16/6145),0]⟩,
  ⟨3,![0,(-2048/5121),(64/5121),(-1025/5121),0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨0,![(-4097/6145),0,(1024/6145),(-16/6145),0]⟩,
  ⟨3,![0,(-2048/5121),(64/5121),(-1025/5121),0]⟩,
  ⟨0,fun _ => 0⟩]
private def row (a : Fin 5) (T : Finset (Fin 4)) : Bound 4 :=
  ((![rows0,rows1,rows2,rows3,rows4] a)[supportMask T]?).getD ⟨0, fun _ => 0⟩

private theorem bounds (a : Fin 5) : ∀ T, ¬ (reducedCycle.face a).data.target ⊆ T →
    (row a T).Valid (sourceCycle.face a).data (liftSlot a) T (3918/241) := by
  revert a; decide +kernel

theorem lift_passes : AllLifts sourceCycle reducedCycle liftSlot := by
  intro a
  apply lifts_of_bounds _ _ _ (q := (3918/241)) (by decide +kernel)
    (by revert a; decide +kernel) (row a) (bounds a)

theorem elimination_by_lifts : SchurMatch sourceCycle reducedCycle pivot keep ∧
    sourceGeometry.Conclusion sourceCycle ∧ reducedGeometry.Conclusion reducedCycle :=
  preserves_cycle sourceCycle reducedCycle pivot keep liftSlot sourceGeometry reducedGeometry
    deletion_matches sourceCycle_fits sourceCycle_valid sourceGeometry_valid sourceCaps_strict
    sourceSeparated reducedCycle_fits reducedGeometry_valid reducedCaps_strict reducedSeparated
    (by decide +kernel) lift_passes

end Sample8306138

namespace Sample10460748
def liftSlot : Fin 5 → Fin 5 := ![3,3,3,3,3]

theorem lift_labels : ∀ a, (sourceCycle.face a).order (liftSlot a) = pivot := by decide +kernel

private def rows0 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(32/129),0,0,(-1/129),0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨3,![0,0,-1,-1,0]⟩,
  ⟨3,![(32/129),0,(-1/129),(-1/129),0]⟩,
  ⟨3,![0,(1/3),(-1/3),-1,0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨3,![0,0,0,(-1/1025),(32/1025)]⟩,
  ⟨0,![(-1025/1281),0,0,(-4/1281),(128/1281)]⟩,
  ⟨3,![0,(-2048/1537),0,(-513/1537),(32/1537)]⟩,
  ⟨3,![(16448/67329),(-2048/67329),0,(-57/7481),(32/67329)]⟩,
  ⟨3,![0,0,(-1/1025),(-1/1025),(32/1025)]⟩,
  ⟨0,![(-1025/1281),0,(-4/1281),(-4/1281),(128/1281)]⟩,
  ⟨3,![0,(-2047/3843),(-4609/3843),(-515/3843),(104/3843)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows1 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(32/129),0,0,(-1/129),0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨3,![0,0,-1,-1,0]⟩,
  ⟨3,![(32/129),0,(-1/129),(-1/129),0]⟩,
  ⟨3,![0,(16/513),(-1/513),-1,0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨1,![0,-1,0,0,-64]⟩,
  ⟨1,![0,-1,0,0,-64]⟩,
  ⟨3,![0,0,(-1/3),-1,(1/3)]⟩,
  ⟨3,![(32/129),0,(-1/387),(-1/129),(1/387)]⟩,
  ⟨4,![0,(32/2563),(-2/2563),0,(-513/2563)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows2 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨3,![0,(32/1025),0,(-1/1025),0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨3,![0,0,-1,-1,0]⟩,
  ⟨3,![(16/513),0,(-1/513),-1,0]⟩,
  ⟨3,![0,(32/1025),(-1/1025),(-1/1025),0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨3,![0,0,0,(-1/129),(32/129)]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨4,![0,(128/1281),0,(-4/1281),(-1025/1281)]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨3,![0,0,(-1/129),(-1/129),(32/129)]⟩,
  ⟨3,![(16/66177),0,(-1/66177),(-1/129),(32/129)]⟩,
  ⟨4,![0,(128/1281),(-4/1281),(-4/1281),(-1025/1281)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows3 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨0,![-1,-64,0,0,0]⟩,
  ⟨3,![0,0,(32/1025),(-1/1025),0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨3,![0,(-2048/1537),(32/1537),(-513/1537),0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨3,![0,0,0,-1,-1]⟩,
  ⟨3,![(16/513),0,0,-1,(-1/513)]⟩,
  ⟨3,![0,(1/3),0,-1,(-1/3)]⟩,
  ⟨1,![(32/2563),(-513/2563),0,0,(-2/2563)]⟩,
  ⟨3,![0,0,(32/1025),(-1/1025),(-1/1025)]⟩,
  ⟨3,![(16/525825),0,(32/1025),(-1/1025),(-1/525825)]⟩,
  ⟨3,![0,(-2047/3843),(104/3843),(-515/3843),(-4609/3843)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows4 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(32/129),0,0,(-1/129),0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨3,![0,0,(32/1025),(-1/1025),0]⟩,
  ⟨0,![(-1025/1281),0,(128/1281),(-4/1281),0]⟩,
  ⟨3,![0,(-2048/1537),(32/1537),(-513/1537),0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨0,![(-1025/1281),0,(128/1281),(-4/1281),0]⟩,
  ⟨3,![0,(-2048/1537),(32/1537),(-513/1537),0]⟩,
  ⟨0,fun _ => 0⟩]
private def row (a : Fin 5) (T : Finset (Fin 4)) : Bound 4 :=
  ((![rows0,rows1,rows2,rows3,rows4] a)[supportMask T]?).getD ⟨0, fun _ => 0⟩

private theorem bounds (a : Fin 5) : ∀ T, ¬ (reducedCycle.face a).data.target ⊆ T →
    (row a T).Valid (sourceCycle.face a).data (liftSlot a) T (10673/1025) := by
  revert a; decide +kernel

theorem lift_passes : AllLifts sourceCycle reducedCycle liftSlot := by
  intro a
  apply lifts_of_bounds _ _ _ (q := (10673/1025)) (by decide +kernel)
    (by revert a; decide +kernel) (row a) (bounds a)

theorem elimination_by_lifts : SchurMatch sourceCycle reducedCycle pivot keep ∧
    sourceGeometry.Conclusion sourceCycle ∧ reducedGeometry.Conclusion reducedCycle :=
  preserves_cycle sourceCycle reducedCycle pivot keep liftSlot sourceGeometry reducedGeometry
    deletion_matches sourceCycle_fits sourceCycle_valid sourceGeometry_valid sourceCaps_strict
    sourceSeparated reducedCycle_fits reducedGeometry_valid reducedCaps_strict reducedSeparated
    (by decide +kernel) lift_passes

end Sample10460748

namespace Sample10723052
def liftSlot : Fin 5 → Fin 5 := ![0,0,0,0,0]

theorem lift_labels : ∀ a, (sourceCycle.face a).order (liftSlot a) = pivot := by decide +kernel

theorem lift_fails : ¬ AllLifts sourceCycle reducedCycle liftSlot := by
  intro h
  apply fails_at_origin (sourceCycle.face 0).data (liftSlot 0)
    (reducedCycle.face 0).data.loser (by decide +kernel) (by decide +kernel) (h 0)

end Sample10723052

namespace SampleN1
def liftSlot : Fin 5 → Fin 5 := ![0,0,0,0,0]

theorem lift_labels : ∀ a, (sourceCycle.face a).order (liftSlot a) = pivot := by decide +kernel

theorem lift_fails : ¬ AllLifts sourceCycle reducedCycle liftSlot := by
  intro h
  apply fails_at_origin (sourceCycle.face 0).data (liftSlot 0)
    (reducedCycle.face 0).data.loser (by decide +kernel) (by decide +kernel) (h 0)

end SampleN1

namespace SampleN2
def liftSlot : Fin 5 → Fin 5 := ![3,3,3,3,3]

theorem lift_labels : ∀ a, (sourceCycle.face a).order (liftSlot a) = pivot := by decide +kernel

private def rows0 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(32/129),0,0,(-1/129),0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(32/129),0,0,(-1/129),0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨3,![0,0,0,(-1/1025),(32/1025)]⟩,
  ⟨0,![(-1025/1153),0,0,(-4/1153),(128/1153)]⟩,
  ⟨3,![0,(-2048/1537),0,(-513/1537),(32/1537)]⟩,
  ⟨3,![(16416/67201),(-2048/67201),0,(-513/67201),(32/67201)]⟩,
  ⟨3,![0,0,0,(-1/1025),(32/1025)]⟩,
  ⟨0,![(-1025/1153),0,0,(-4/1153),(128/1153)]⟩,
  ⟨4,![0,(64/1537),(128/1537),(-32/1537),(-1/1537)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows1 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(32/129),0,0,(-1/129),0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(32/129),0,0,(-1/129),0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨1,![0,-1,0,0,-64]⟩,
  ⟨1,![0,-1,0,0,-64]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(32/129),0,0,(-1/129),0]⟩,
  ⟨4,![0,(32/2561),(-2/2561),0,(-513/2561)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows2 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨3,![0,(32/1025),0,(-1/1025),0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![0,(32/1025),0,(-1/1025),0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨3,![0,0,0,(-1/129),(32/129)]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨4,![0,(128/1153),0,(-4/1153),(-1025/1153)]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨3,![0,0,0,(-1/129),(32/129)]⟩,
  ⟨3,![0,0,0,(-1/129),(32/129)]⟩,
  ⟨4,![0,(128/1153),0,(-4/1153),(-1025/1153)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows3 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨0,![-1,-64,0,0,0]⟩,
  ⟨3,![0,0,(32/1025),(-1/1025),0]⟩,
  ⟨0,![-1,0,0,0,0]⟩,
  ⟨3,![0,(-2048/1537),(32/1537),(-513/1537),0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨1,![(32/2561),(-513/2561),0,0,(-2/2561)]⟩,
  ⟨3,![0,0,(32/1025),(-1/1025),0]⟩,
  ⟨3,![0,0,(32/1025),(-1/1025),0]⟩,
  ⟨2,![0,(64/1537),(-1/1537),(-32/1537),(128/1537)]⟩,
  ⟨0,fun _ => 0⟩]
private def rows4 : Array (Bound 4) := #[
  ⟨3,![0,0,0,-1,0]⟩,
  ⟨3,![(32/129),0,0,(-1/129),0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨3,![0,0,(32/1025),(-1/1025),0]⟩,
  ⟨0,![(-1025/1153),0,(128/1153),(-4/1153),0]⟩,
  ⟨3,![0,(-2048/1537),(32/1537),(-513/1537),0]⟩,
  ⟨0,fun _ => 0⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨1,![0,-1,0,0,0]⟩,
  ⟨4,![0,0,0,0,-1]⟩,
  ⟨0,![(-1025/1153),0,(128/1153),(-4/1153),0]⟩,
  ⟨3,![0,(-2048/1537),(32/1537),(-513/1537),0]⟩,
  ⟨0,fun _ => 0⟩]
private def row (a : Fin 5) (T : Finset (Fin 4)) : Bound 4 :=
  ((![rows0,rows1,rows2,rows3,rows4] a)[supportMask T]?).getD ⟨0, fun _ => 0⟩

private theorem bounds (a : Fin 5) : ∀ T, ¬ (reducedCycle.face a).data.target ⊆ T →
    (row a T).Valid (sourceCycle.face a).data (liftSlot a) T (9977/1025) := by
  revert a; decide +kernel

theorem lift_passes : AllLifts sourceCycle reducedCycle liftSlot := by
  intro a
  apply lifts_of_bounds _ _ _ (q := (9977/1025)) (by decide +kernel)
    (by revert a; decide +kernel) (row a) (bounds a)

theorem elimination_by_lifts : SchurMatch sourceCycle reducedCycle pivot keep ∧
    sourceGeometry.Conclusion sourceCycle ∧ reducedGeometry.Conclusion reducedCycle :=
  preserves_cycle sourceCycle reducedCycle pivot keep liftSlot sourceGeometry reducedGeometry
    deletion_matches sourceCycle_fits sourceCycle_valid sourceGeometry_valid sourceCaps_strict
    sourceSeparated reducedCycle_fits reducedGeometry_valid reducedCaps_strict reducedSeparated
    (by decide +kernel) lift_passes

end SampleN2

def catalogueSlots : Fin 7 → Fin 5 → Fin 5 := ![Sample2088412.liftSlot,Sample6289001.liftSlot,Sample8306138.liftSlot,Sample10460748.liftSlot,Sample10723052.liftSlot,SampleN1.liftSlot,SampleN2.liftSlot]

/-- Exact classification of the lift hypothesis in catalogue order. -/
theorem catalogue_lift_verdict (i : Fin 7) :
    AllLifts (catalogueModel i).source (catalogueModel i).reduced (catalogueSlots i) ↔
      i = 2 ∨ i = 3 ∨ i = 6 := by
  fin_cases i
  · exact ⟨fun h => (Sample2088412.lift_fails h).elim, fun h => (by decide : ¬ _) h |>.elim⟩
  · exact ⟨fun h => (Sample6289001.lift_fails h).elim, fun h => (by decide : ¬ _) h |>.elim⟩
  · exact ⟨fun _ => by decide, fun _ => Sample8306138.lift_passes⟩
  · exact ⟨fun _ => by decide, fun _ => Sample10460748.lift_passes⟩
  · exact ⟨fun h => (Sample10723052.lift_fails h).elim, fun h => (by decide : ¬ _) h |>.elim⟩
  · exact ⟨fun h => (SampleN1.lift_fails h).elim, fun h => (by decide : ¬ _) h |>.elim⟩
  · exact ⟨fun _ => by decide, fun _ => SampleN2.lift_passes⟩

end Maths.LotkaVolterraRelayReduction.Catalogue
