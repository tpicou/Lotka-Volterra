import Maths.LotkaVolterraRelayReduction.CatalogueInput

/-! Source and reduced cycle certificates for the pruned six-species witness manifest. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue.SampleN2
open CertifiedFace
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A : Fin 6 → Fin 6 → ℚ := ![![-1,0,0,0,0,4],![0,-1,64,0,32,0],![0,0,-1,8,2,0],![0,0,-64,-1,0,32],![0,-16,0,0,-1,0],![-32,0,0,-32,0,-1]]
def r : Fin 6 → ℚ := ![-77,-1749,-176,-275,728,1177]
def pivot : Fin 6 := 5
def keep : Fin 5 → Fin 6 := ![0,1,2,3,4]
def reducedA := schurA A pivot keep
def reducedR := schurR A r pivot keep

def source1Order : Fin 5 → Fin 6 := ![0,2,4,5,3]
def source1 : CertifiedFace.Input (Fin 5) where
  A i j := A (source1Order i) (source1Order j)
  r i := r (source1Order i)
  loser := 4
  cap := ![4636,300659,729,1178,37422]
  weight := ![(224643/7094),(727/176),1,(17304605/8349638),0]
  loss := ![(-1024/129),-64,-128,(32/129),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-639/88),0,0],
    ![1,0,0,0,0],
    ![0,(727/176),1,0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-1040314639/8349638),0],
    ![(224643/7094),0,0,(17304605/8349638),0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(-639/88),(-1040314639/8349638),0],
    ![(224643/7094),0,(-639/88),(17304605/8349638),0],
    ![0,(727/176),1,(-1040314639/8349638),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,(1/513),0,0,(8/513)],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,(1/513),(2/513),0,(8/513)],
    ![1,0,0,0,0],
    ![0,0,0,(7658769/8349638),(306067/78034)],
    ![(1025/1153),0,0,(4/1153),(-128/1153)],
    ![0,(-157980825875/959506064),0,(-515961494287/12833393606),(14377152/5451739)],
    ![(224643/7094),(727/176),0,(17304605/8349638),0],
    ![0,0,(-639/88),(7658769/8349638),(306067/78034)],
    ![(1025/1153),0,0,(4/1153),(-128/1153)],
    ![0,(-64/1537),(-128/1537),(32/1537),(1/1537)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 30] : List Nat).contains (supportMask T)

theorem source1_valid : source1.Valid := by decide +kernel

def source1Sink : Sink source1 where
  node := ![(4631/129),1280,728,(3641/129),0]
  diag := ![1,(1/65),1,(1/8),0]
  gap := (1/128)
  L := ![![1,0,0,0,0],![0,1,(-128/63),0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(127/64),(63/4160),(503681/262080),(15/64),0]
theorem source1Sink_valid : source1Sink.Valid := by decide +kernel

def source1Branch : Branch source1 where
  invader := 2
  source := {
    node := ![(890263/67201),(445368/67201),0,(1516185/67201),(1534093/67201)]
    diag := ![1,1,0,(1/8),(1/8)]
    gap := (1/16)
    L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(15/8),(15/8),0,(1/8),(1/8)] }
theorem source1Branch_valid : source1Branch.Valid := by decide +kernel

def source2Order : Fin 5 → Fin 6 := ![0,1,4,5,2]
def source2 : CertifiedFace.Input (Fin 5) where
  A i j := A (source2Order i) (source2Order j)
  r i := r (source2Order i)
  loser := 4
  cap := ![4636,19263756,729,1178,300659]
  weight := ![(168/11),1,(125/52),1,0]
  loss := ![0,(-32/513),(2/513),0,1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-1539/52),0,0],
    ![1,0,0,0,0],
    ![0,1,(125/52),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-661/11),0],
    ![(168/11),0,0,1,0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(-1539/52),(-661/11),0],
    ![(168/11),0,(-1539/52),1,0],
    ![0,1,(125/52),(-661/11),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,1,0,0,64],
    ![1,0,0,0,0],
    ![0,0,(-8195/52),0,-64],
    ![1,0,0,0,0],
    ![0,(-32/2561),(2/2561),0,(513/2561)],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,1,0,0,64],
    ![0,1,0,0,64],
    ![0,0,(-8195/52),(-661/11),-64],
    ![(168/11),0,(-8195/52),1,-64],
    ![0,(-32/2561),(2/2561),0,(513/2561)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source2_valid : source2.Valid := by decide +kernel

def source2Sink : Sink source2 where
  node := ![(4631/129),(21547/513),(28712/513),(3641/129),0]
  diag := ![1,1,2,(1/8),0]
  gap := (1/16)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(15/8),(15/8),(31/8),(1/8),0]
theorem source2Sink_valid : source2Sink.Valid := by decide +kernel

def source2Branch : Branch source2 where
  invader := 1
  source := {
    node := ![(4631/129),0,728,(3641/129),1280]
    diag := ![1,0,1,(1/8),(1/65)]
    gap := (1/128)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,(-128/63),0,1]]
    piv := ![(127/64),0,(503681/262080),(15/64),(63/4160)] }
theorem source2Branch_valid : source2Branch.Valid := by decide +kernel

def source3Order : Fin 5 → Fin 6 := ![1,3,4,5,0]
def source3 : CertifiedFace.Input (Fin 5) where
  A i j := A (source3Order i) (source3Order j)
  r i := r (source3Order i)
  loser := 4
  cap := ![19263756,37422,729,1178,4636]
  weight := ![1,(1176/275),(125/52),1,0]
  loss := ![0,(-128/1025),0,(4/1025),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-1539/52),0,0],
    ![1,0,(125/52),0,0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,(-37357/275),0],
    ![1,0,0,0,0],
    ![0,(1176/275),0,1,0],
    ![1,0,0,0,0],
    ![0,0,(-1539/52),(-37357/275),0],
    ![1,0,(125/52),(-37357/275),0],
    ![0,(1176/275),(-1539/52),1,0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,(-719/11825),(401408/11825)],
    ![1,0,0,0,0],
    ![0,(-128/1153),0,(4/1153),(1025/1153)],
    ![1,0,0,0,0],
    ![0,0,(-1539/52),(-719/11825),(401408/11825)],
    ![1,0,(125/52),(-719/11825),(401408/11825)],
    ![0,(-128/1153),0,(4/1153),(1025/1153)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source3_valid : source3.Valid := by decide +kernel

def source3Sink : Sink source3 where
  node := ![(21547/513),(37389/1025),(28712/513),(9977/1025),0]
  diag := ![1,1,2,1,0]
  gap := (1/2)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![1,1,3,1,0]
theorem source3Sink_valid : source3Sink.Valid := by decide +kernel

def source3Branch : Branch source3 where
  invader := 1
  source := {
    node := ![(21547/513),0,(28712/513),(3641/129),(4631/129)]
    diag := ![1,0,2,(1/8),1]
    gap := (1/16)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(15/8),0,(31/8),(1/8),(15/8)] }
theorem source3Branch_valid : source3Branch.Valid := by decide +kernel

def source4Order : Fin 5 → Fin 6 := ![1,2,3,5,4]
def source4 : CertifiedFace.Input (Fin 5) where
  A i j := A (source4Order i) (source4Order j)
  r i := r (source4Order i)
  loser := 4
  cap := ![19263756,300659,37422,1178,729]
  weight := ![1,(236910064/489841),(103466/44531),(3310912/44531),0]
  loss := ![-16,(-1049600/1537),(-8192/1537),(-262144/1537),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,64,0,0,0],
    ![0,0,1,0,0],
    ![1,0,0,0,0],
    ![0,(1/513),(8/513),0,0],
    ![1,(64/513),(512/513),0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,64,0,0,0],
    ![0,0,(-728701362/502087025),(-23318443584/502087025),0],
    ![1,0,0,0,0],
    ![0,(331997198768/752885617),(136227370/68444147),(4359275840/68444147),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-489495040/489841)],
    ![(7832410481/251288433),0,0,0,(-473820128/251288433)],
    ![0,(278400304/489841),0,0,(6118688/44531)],
    ![(-32/2561),(513/2561),0,0,(2/2561)],
    ![0,0,1,0,0],
    ![0,0,1,0,0],
    ![0,(1/513),(8/513),0,(2/513)],
    ![(-32/265217),(513/265217),(4104/265217),0,(2/265217)],
    ![0,0,0,0,(-489495040/489841)],
    ![(7832410481/251288433),0,0,0,(-473820128/251288433)],
    ![0,(278400304/489841),0,0,(6118688/44531)],
    ![(-32/2561),(513/2561),0,0,(2/2561)],
    ![0,0,(-728701362/502087025),(-23318443584/502087025),(-489495040/489841)],
    ![(7832410481/251288433),0,(-728701362/502087025),(-23318443584/502087025),(-473820128/251288433)],
    ![0,(-64/1537),(1/1537),(32/1537),(-128/1537)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 19, 20, 21, 22, 23, 27, 30] : List Nat).contains (supportMask T)

theorem source4_valid : source4.Valid := by decide +kernel

def source4Sink : Sink source4 where
  node := ![(4909355/1537),(118712/1537),(48653/1537),(252153/1537),0]
  diag := ![(1/65537),1,(1/8),(1/8),0]
  gap := (1/131072)
  L := ![![1,(-4194304/65535),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(65535/4295032832),(545353472278529/281474976645120),(16383/65536),(16383/65536),0]
theorem source4Sink_valid : source4Sink.Valid := by decide +kernel

def source4Branch : Branch source4 where
  invader := 1
  source := {
    node := ![(21547/513),0,(37389/1025),(9977/1025),(28712/513)]
    diag := ![1,0,1,1,2]
    gap := (1/2)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![1,0,1,1,3] }
theorem source4Branch_valid : source4Branch.Valid := by decide +kernel

def source5Order : Fin 5 → Fin 6 := ![0,2,3,5,1]
def source5 : CertifiedFace.Input (Fin 5) where
  A i j := A (source5Order i) (source5Order j)
  r i := r (source5Order i)
  loser := 4
  cap := ![4636,300659,37422,1178,19263756]
  weight := ![(4949111/457563),(20227/5676),1,(72213601/48959241),0]
  loss := ![(-524288/67201),(73792/67201),(66048/67201),(16384/67201),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,1,0,0],
    ![1,0,0,0,0],
    ![0,(1/513),(8/513),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-1204233873/16319747),0],
    ![(2860413/152521),0,0,(20022891/16319747),0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(3897197/1677731),(97429925/179517217),0],
    ![(1025/1153),0,(-128/1153),(4/1153),0],
    ![0,(-57711201275/1067036916),(46095191/24250839),(-33643251823/2594839773),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,1,0,0],
    ![1,0,0,0,0],
    ![0,(1/513),(8/513),0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,0,1],
    ![(1025/1153),0,(-128/1153),(4/1153),0],
    ![0,(-57711201275/1067036916),(46095191/24250839),(-33643251823/2594839773),0],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] : List Nat).contains (supportMask T)

theorem source5_valid : source5.Valid := by decide +kernel

def source5Sink : Sink source5 where
  node := ![(890263/67201),(445368/67201),(1534093/67201),(1516185/67201),0]
  diag := ![1,1,(1/8),(1/8),0]
  gap := (1/16)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(15/8),(15/8),(1/8),(1/8),0]
theorem source5Sink_valid : source5Sink.Valid := by decide +kernel

def source5Branch : Branch source5 where
  invader := 0
  source := {
    node := ![0,(118712/1537),(48653/1537),(252153/1537),(4909355/1537)]
    diag := ![0,1,(1/8),(1/8),(1/65537)]
    gap := (1/131072)
    L := ![![0,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,(-4194304/65535),0,0,1]]
    piv := ![0,(545353472278529/281474976645120),(16383/65536),(16383/65536),(65535/4295032832)] }
theorem source5Branch_valid : source5Branch.Valid := by decide +kernel

def sourceCycle : CertifiedCycle.Packet 6 5 5 where
  A := A
  r := r
  q := ![1000,10,132,13,16,1]
  node := ![![(890263/67201),0,(445368/67201),(1534093/67201),0,(1516185/67201)],![(4631/129),0,1280,0,728,(3641/129)],![(4631/129),(21547/513),0,0,(28712/513),(3641/129)],![0,(21547/513),0,(37389/1025),(28712/513),(9977/1025)],![0,(4909355/1537),(118712/1537),(48653/1537),0,(252153/1537)]]
  face := ![⟨source1Order,source1,source1Branch,source1Sink⟩,
    ⟨source2Order,source2,source2Branch,source2Sink⟩,
    ⟨source3Order,source3,source3Branch,source3Sink⟩,
    ⟨source4Order,source4,source4Branch,source4Sink⟩,
    ⟨source5Order,source5,source5Branch,source5Sink⟩]
theorem sourceCycle_fits : sourceCycle.Fits := by decide +kernel
theorem sourceCycle_valid (a : Fin 5) : (sourceCycle.face a).Valid := by
  fin_cases a
  · exact ⟨source1_valid,source1Branch_valid,source1Sink_valid⟩
  · exact ⟨source2_valid,source2Branch_valid,source2Sink_valid⟩
  · exact ⟨source3_valid,source3Branch_valid,source3Sink_valid⟩
  · exact ⟨source4_valid,source4Branch_valid,source4Sink_valid⟩
  · exact ⟨source5_valid,source5Branch_valid,source5Sink_valid⟩
def sourceGeometry : CertifiedCycle.Geometry 6 5 where
  cap := ![4636,19263756,300659,37422,729,1178]
  facetOf := ![3,0,2,1,4,0]
theorem sourceGeometry_valid : sourceGeometry.Valid sourceCycle := by decide +kernel
theorem sourceCaps_strict : ∀ i, (sourceGeometry.ambient sourceCycle).capRate i < 0 := by decide +kernel
theorem sourceSeparated : CertifiedCycle.Geometry.Separated sourceCycle := by decide +kernel

def reduced1Order : Fin 4 → Fin 5 := ![0,2,4,3]
def reduced1 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced1Order i) (reduced1Order j)
  r i := reducedR (reduced1Order i)
  loser := 3
  cap := ![(4760/129),(1622387/1025),729,(38414/1025)]
  weight := ![(224643/7094),(727/176),1,0]
  loss := ![(-1024/129),-64,-128,1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(224643/7094),0,0,0],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,(-639/88),0],
    ![(224643/7094),0,(-639/88),0],
    ![0,(727/176),1,0],
    ![0,0,0,0],
    ![0,0,0,(306067/78034)],
    ![(1025/1153),0,0,(-128/1153)],
    ![0,(-157980825875/959506064),0,(14377152/5451739)],
    ![(224643/7094),(727/176),0,0],
    ![0,0,(-639/88),(306067/78034)],
    ![(1025/1153),0,0,(-128/1153)],
    ![0,(-64/1537),(-128/1537),(1/1537)],
    ![0,0,0,0]]
  reject T := ([2, 3, 9, 13, 14] : List Nat).contains (supportMask T)

theorem reduced1_valid : reduced1.Valid := by decide +kernel

def reduced1Sink : Sink reduced1 where
  node := ![(4631/129),1280,728,0]
  diag := ![1,(1/65),1,0]
  gap := (1/128)
  L := ![![1,0,0,0],![0,1,(-128/63),0],![0,0,1,0],![0,0,0,0]]
  piv := ![(16511/64),(63/4160),(503681/262080),0]
theorem reduced1Sink_valid : reduced1Sink.Valid := by decide +kernel

def reduced1Branch : Branch reduced1 where
  invader := 2
  source := {
    node := ![(890263/67201),(445368/67201),0,(1534093/67201)]
    diag := ![1,1,0,(1/8)]
    gap := (1/2)
    L := ![![1,0,0,(256/257)],![0,1,0,0],![0,0,0,0],![0,0,0,1]]
    piv := ![257,1,0,(253/1028)] }
theorem reduced1Branch_valid : reduced1Branch.Valid := by decide +kernel

def reduced2Order : Fin 4 → Fin 5 := ![0,1,4,2]
def reduced2 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced2Order i) (reduced2Order j)
  r i := reducedR (reduced2Order i)
  loser := 3
  cap := ![(4760/129),(125952268/1025),729,(1622387/1025)]
  weight := ![1,1,(125/52),0]
  loss := ![0,(-32/513),(2/513),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,(-1539/52),0],
    ![1,0,(-1539/52),0],
    ![0,1,(125/52),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![0,0,0,1],
    ![0,1,0,64],
    ![0,1,0,64],
    ![0,0,(-8195/52),-64],
    ![1,0,(-8195/52),-64],
    ![0,(-32/2561),(2/2561),(513/2561)],
    ![0,0,0,0]]
  reject T := ([2, 3, 8, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced2_valid : reduced2.Valid := by decide +kernel

def reduced2Sink : Sink reduced2 where
  node := ![(4631/129),(21547/513),(28712/513),0]
  diag := ![1,1,2,0]
  gap := (1/2)
  L := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![257,1,3,0]
theorem reduced2Sink_valid : reduced2Sink.Valid := by decide +kernel

def reduced2Branch : Branch reduced2 where
  invader := 1
  source := {
    node := ![(4631/129),0,728,1280]
    diag := ![1,0,1,(1/65)]
    gap := (1/128)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,(-128/63),1]]
    piv := ![(16511/64),0,(503681/262080),(63/4160)] }
theorem reduced2Branch_valid : reduced2Branch.Valid := by decide +kernel

def reduced3Order : Fin 4 → Fin 5 := ![1,3,4,0]
def reduced3 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced3Order i) (reduced3Order j)
  r i := reducedR (reduced3Order i)
  loser := 3
  cap := ![(125952268/1025),(38414/1025),729,(4760/129)]
  weight := ![1,1,(125/52),0]
  loss := ![0,(-128/1025),0,1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,1,0,0],
    ![1,0,0,0],
    ![0,0,(-1539/52),0],
    ![1,0,(125/52),0],
    ![0,1,(-1539/52),0],
    ![0,0,0,0],
    ![0,0,0,(1024/129)],
    ![1,0,0,0],
    ![0,(-128/1153),0,(1025/1153)],
    ![1,0,0,0],
    ![0,0,(-1539/52),(1024/129)],
    ![1,0,(125/52),(1024/129)],
    ![0,(-128/1153),0,(1025/1153)],
    ![0,0,0,0]]
  reject T := ([1, 3, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced3_valid : reduced3.Valid := by decide +kernel

def reduced3Sink : Sink reduced3 where
  node := ![(21547/513),(37389/1025),(28712/513),0]
  diag := ![1,1,2,0]
  gap := (1/2)
  L := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![1,2049,3,0]
theorem reduced3Sink_valid : reduced3Sink.Valid := by decide +kernel

def reduced3Branch : Branch reduced3 where
  invader := 1
  source := {
    node := ![(21547/513),0,(28712/513),(4631/129)]
    diag := ![1,0,2,1]
    gap := (1/2)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]
    piv := ![1,0,3,257] }
theorem reduced3Branch_valid : reduced3Branch.Valid := by decide +kernel

def reduced4Order : Fin 4 → Fin 5 := ![1,2,3,4]
def reduced4 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced4Order i) (reduced4Order j)
  r i := reducedR (reduced4Order i)
  loser := 3
  cap := ![(125952268/1025),(1622387/1025),(38414/1025),729]
  weight := ![(4946/583),(1025/8),1,0]
  loss := ![-16,(-1049600/1537),(-8192/1537),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,1,0,0],
    ![1,64,0,0],
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(-1677188025/7168568),(-1636281/896071),0],
    ![0,0,0,0],
    ![0,0,0,(-1230663/2332)],
    ![(4927598/299079),0,0,(-1025/2052)],
    ![0,(-1636281/4664),0,(-716736/583)],
    ![(-32/2561),(513/2561),0,(2/2561)],
    ![0,0,0,(-1230663/2332)],
    ![(4927598/299079),0,0,(-1025/2052)],
    ![0,(-64/1537),(1/1537),(-128/1537)],
    ![0,0,0,0]]
  reject T := ([1, 2, 3, 5, 11, 14] : List Nat).contains (supportMask T)

theorem reduced4_valid : reduced4.Valid := by decide +kernel

def reduced4Sink : Sink reduced4 where
  node := ![(4909355/1537),(118712/1537),(48653/1537),0]
  diag := ![(1/65537),1,(1/8),0]
  gap := (1/131072)
  L := ![![1,(-4194304/65535),0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(65535/4295032832),(545353472278529/281474976645120),(16793599/65536),0]
theorem reduced4Sink_valid : reduced4Sink.Valid := by decide +kernel

def reduced4Branch : Branch reduced4 where
  invader := 1
  source := {
    node := ![(21547/513),0,(37389/1025),(28712/513)]
    diag := ![1,0,1,2]
    gap := (1/2)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]
    piv := ![1,0,2049,3] }
theorem reduced4Branch_valid : reduced4Branch.Valid := by decide +kernel

def reduced5Order : Fin 4 → Fin 5 := ![0,2,3,1]
def reduced5 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced5Order i) (reduced5Order j)
  r i := reducedR (reduced5Order i)
  loser := 3
  cap := ![(4760/129),(1622387/1025),(38414/1025),(125952268/1025)]
  weight := ![(4949111/457563),(20227/5676),1,0]
  loss := ![(-524288/67201),(73792/67201),(66048/67201),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(2860413/152521),0,0,0],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,(3897197/1677731),0],
    ![(1025/1153),0,(-128/1153),0],
    ![0,(-57711201275/1067036916),(46095191/24250839),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![0,0,0,1],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,0,1],
    ![(1025/1153),0,(-128/1153),0],
    ![0,(-57711201275/1067036916),(46095191/24250839),0],
    ![0,0,0,0]]
  reject T := ([2, 3, 5, 8, 9, 10, 11, 12, 13] : List Nat).contains (supportMask T)

theorem reduced5_valid : reduced5.Valid := by decide +kernel

def reduced5Sink : Sink reduced5 where
  node := ![(890263/67201),(445368/67201),(1534093/67201),0]
  diag := ![1,1,(1/8),0]
  gap := (1/2)
  L := ![![1,0,(256/257),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![257,1,(253/1028),0]
theorem reduced5Sink_valid : reduced5Sink.Valid := by decide +kernel

def reduced5Branch : Branch reduced5 where
  invader := 0
  source := {
    node := ![0,(118712/1537),(48653/1537),(4909355/1537)]
    diag := ![0,1,(1/8),(1/65537)]
    gap := (1/131072)
    L := ![![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,(-4194304/65535),0,1]]
    piv := ![0,(545353472278529/281474976645120),(16793599/65536),(65535/4295032832)] }
theorem reduced5Branch_valid : reduced5Branch.Valid := by decide +kernel

def reducedCycle : CertifiedCycle.Packet 5 4 5 where
  A := reducedA
  r := reducedR
  q := ![1000,10,132,13,16]
  node := ![![(890263/67201),0,(445368/67201),(1534093/67201),0],![(4631/129),0,1280,0,728],![(4631/129),(21547/513),0,0,(28712/513)],![0,(21547/513),0,(37389/1025),(28712/513)],![0,(4909355/1537),(118712/1537),(48653/1537),0]]
  face := ![⟨reduced1Order,reduced1,reduced1Branch,reduced1Sink⟩,
    ⟨reduced2Order,reduced2,reduced2Branch,reduced2Sink⟩,
    ⟨reduced3Order,reduced3,reduced3Branch,reduced3Sink⟩,
    ⟨reduced4Order,reduced4,reduced4Branch,reduced4Sink⟩,
    ⟨reduced5Order,reduced5,reduced5Branch,reduced5Sink⟩]
theorem reducedCycle_fits : reducedCycle.Fits := by decide +kernel
theorem reducedCycle_valid (a : Fin 5) : (reducedCycle.face a).Valid := by
  fin_cases a
  · exact ⟨reduced1_valid,reduced1Branch_valid,reduced1Sink_valid⟩
  · exact ⟨reduced2_valid,reduced2Branch_valid,reduced2Sink_valid⟩
  · exact ⟨reduced3_valid,reduced3Branch_valid,reduced3Sink_valid⟩
  · exact ⟨reduced4_valid,reduced4Branch_valid,reduced4Sink_valid⟩
  · exact ⟨reduced5_valid,reduced5Branch_valid,reduced5Sink_valid⟩
def reducedGeometry : CertifiedCycle.Geometry 5 5 where
  cap := ![(4760/129),(125952268/1025),(1622387/1025),(38414/1025),729]
  facetOf := ![3,0,2,1,4]
theorem reducedGeometry_valid : reducedGeometry.Valid reducedCycle := by decide +kernel
theorem reducedCaps_strict : ∀ i, (reducedGeometry.ambient reducedCycle).capRate i < 0 := by decide +kernel
theorem reducedSeparated : CertifiedCycle.Geometry.Separated reducedCycle := by decide +kernel

theorem deletion_matches : SchurMatch sourceCycle reducedCycle pivot keep := by decide +kernel
theorem connections : SchurMatch sourceCycle reducedCycle pivot keep ∧
    CertifiedCycle.Realizes A r sourceCycle.node sourceCycle.q ∧
    CertifiedCycle.Realizes reducedA reducedR reducedCycle.node reducedCycle.q :=
  preserves_connections sourceCycle reducedCycle pivot keep deletion_matches
    sourceCycle_fits sourceCycle_valid reducedCycle_fits reducedCycle_valid

theorem elimination : SchurMatch sourceCycle reducedCycle pivot keep ∧
    sourceGeometry.Conclusion sourceCycle ∧ reducedGeometry.Conclusion reducedCycle :=
  preserves_attracting_cycle sourceCycle reducedCycle pivot keep sourceGeometry reducedGeometry
    deletion_matches sourceCycle_fits sourceCycle_valid sourceGeometry_valid sourceCaps_strict sourceSeparated
    reducedCycle_fits reducedCycle_valid reducedGeometry_valid reducedCaps_strict reducedSeparated

end Maths.LotkaVolterraRelayReduction.Catalogue.SampleN2
