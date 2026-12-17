import Maths.LotkaVolterraRelayReduction.CatalogueInput

/-! Source and reduced cycle certificates for the pruned six-species witness manifest. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue.SampleN1
open CertifiedFace
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A : Fin 6 → Fin 6 → ℚ := ![![-1,0,0,16,32,0],![0,-1,32,0,0,16],![0,-16,-1,0,0,0],![-32,0,0,-1,0,0],![-16,0,0,0,-1,8],![0,0,16,0,-64,-1]]
def r : Fin 6 → ℚ := ![-1339,-1678,174,1693,455,797]
def pivot : Fin 6 := 0
def keep : Fin 5 → Fin 6 := ![1,2,3,4,5]
def reducedA := schurA A pivot keep
def reducedR := schurR A r pivot keep

def source1Order : Fin 5 → Fin 6 := ![0,1,3,5,2]
def source1 : CertifiedFace.Input (Fin 5) where
  A i j := A (source1Order i) (source1Order j)
  r i := r (source1Order i)
  loser := 4
  cap := ![961446,61491,1694,3598,175]
  weight := ![(1692/1339),1,1,(1679/797),0]
  loss := ![0,-16,0,-256,1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-25733/1339),0,0],
    ![(1692/1339),0,1,0,0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,(-11073/797),0],
    ![1,0,0,0,0],
    ![0,1,0,(1679/797),0],
    ![1,0,0,0,0],
    ![0,0,(-25733/1339),(-11073/797),0],
    ![(1692/1339),0,1,(-11073/797),0],
    ![0,1,(-25733/1339),(1679/797),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-52368/797)],
    ![1,0,0,0,0],
    ![0,(838685/408861),0,0,(-26864/408861)],
    ![1,0,0,0,0],
    ![0,0,(-25733/1339),0,(-52368/797)],
    ![(1692/1339),0,1,0,(-52368/797)],
    ![0,(838685/408861),(-25733/1339),0,(-26864/408861)],
    ![(1692/1339),(838685/408861),1,0,(-26864/408861)],
    ![0,0,0,(-11073/797),-288],
    ![1,0,0,0,0],
    ![0,(-16/4609),0,(-256/4609),(1/4609)],
    ![1,0,0,0,0],
    ![0,0,(-25733/1339),(-11073/797),-288],
    ![(1692/1339),0,1,(-11073/797),-288],
    ![0,(-16/4609),0,(-256/4609),(1/4609)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 17, 19, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source1_valid : source1.Valid := by decide +kernel

def source1Sink : Sink source1 where
  node := ![(2861/57),11074,(4949/57),797,0]
  diag := ![1,(1/4097),(1/2),1,0]
  gap := (1/8192)
  L := ![![1,0,0,0,0],![0,1,0,(-65536/4095),0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(8191/4096),(4095/16781312),(4095/4096),(133127200769/68719472640),0]
theorem source1Sink_valid : source1Sink.Valid := by decide +kernel

def source1Branch : Branch source1 where
  invader := 3
  source := {
    node := ![(2861/57),(3890/513),(4949/57),0,(27022/513)]
    diag := ![1,1,(1/2),0,2]
    gap := (1/4)
    L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,1]]
    piv := ![(3/2),(3/2),(1/2),0,(7/2)] }
theorem source1Branch_valid : source1Branch.Valid := by decide +kernel

def source2Order : Fin 5 → Fin 6 := ![0,3,4,5,1]
def source2 : CertifiedFace.Input (Fin 5) where
  A i j := A (source2Order i) (source2Order j)
  r i := r (source2Order i)
  loser := 4
  cap := ![961446,1694,29240,3598,61491]
  weight := ![(140774847/5097779),(881297/49493),1,8,0]
  loss := ![(16384/263681),(262144/263681),(-525312/263681),(16400/263681),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-2161623961/5097779),0,0,0],
    ![(72299060975/2615160627),(464775569/25389909),0,0,0],
    ![0,0,(-1889634477/5097779),0,0],
    ![(195095005/15293337),0,(5574143/148479),0,0],
    ![0,(-2161623961/5097779),(-1889634477/5097779),0,0],
    ![(-16/1025),(-256/1025),(513/1025),0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-2161623961/5097779),0,0,0],
    ![(72299060975/2615160627),(464775569/25389909),0,0,0],
    ![0,0,(-64/513),(1/513),0],
    ![(513/1025),0,(32/1025),(256/1025),0],
    ![0,0,(-64/513),(1/513),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![(-16/1025),(-256/1025),(513/1025),0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-2161623961/5097779),0,0,0],
    ![(72299060975/2615160627),(464775569/25389909),0,0,0],
    ![0,0,(-64/513),(1/513),0],
    ![(513/1025),0,(32/1025),(256/1025),0],
    ![0,0,(-64/513),(1/513),0],
    ![0,0,0,0,0]]
  reject T := ([1, 7, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 30] : List Nat).contains (supportMask T)

theorem source2_valid : source2.Valid := by decide +kernel

def source2Sink : Sink source2 where
  node := ![(13427829/263681),(16721405/263681),(3092319/263681),(12245341/263681),0]
  diag := ![1,(1/2),2,(1/4),0]
  gap := (1/8)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(7/4),(3/4),(15/4),(1/4),0]
theorem source2Sink_valid : source2Sink.Valid := by decide +kernel

def source2Branch : Branch source2 where
  invader := 2
  source := {
    node := ![(2861/57),(4949/57),0,797,11074]
    diag := ![1,(1/2),0,1,(1/4097)]
    gap := (1/8192)
    L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,(-65536/4095),1]]
    piv := ![(8191/4096),(4095/4096),0,(133127200769/68719472640),(4095/16781312)] }
theorem source2Branch_valid : source2Branch.Valid := by decide +kernel

def source3Order : Fin 5 → Fin 6 := ![0,2,4,5,3]
def source3 : CertifiedFace.Input (Fin 5) where
  A i j := A (source3Order i) (source3Order j)
  r i := r (source3Order i)
  loser := 4
  cap := ![961446,175,29240,3598,1694]
  weight := ![(29102/1339),128,1,8,0]
  loss := ![(-16416/1025),(-131072/1025),(-1024/1025),(-8192/1025),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-244357/1339),0,0],
    ![(3960238/686907),0,(1025/513),0,0],
    ![0,0,(-244357/1339),0,0],
    ![(3960238/686907),0,(1025/513),0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-64/513),(1/513),0],
    ![(513/1025),0,(32/1025),(256/1025),0],
    ![0,(16/513),(-64/513),(1/513),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-465632/1339)],
    ![(14950750/686907),0,0,0,(256/513)],
    ![0,0,0,0,(-465632/1339)],
    ![(14950750/686907),0,0,0,(256/513)],
    ![0,0,(-244357/1339),0,(-465632/1339)],
    ![(-16/1025),0,(513/1025),0,(-256/1025)],
    ![0,0,(-244357/1339),0,(-465632/1339)],
    ![(-16/1025),0,(513/1025),0,(-256/1025)],
    ![0,0,0,0,(-465632/1339)],
    ![(14950750/686907),0,0,0,(256/513)],
    ![0,0,0,0,(-465632/1339)],
    ![(14950750/686907),0,0,0,(256/513)],
    ![0,0,(-64/513),(1/513),0],
    ![(29102/1339),0,1,8,0],
    ![0,(16/513),(-64/513),(1/513),0],
    ![0,0,0,0,0]]
  reject T := ([1, 3, 9, 11, 12, 13, 14, 21, 23, 28, 30] : List Nat).contains (supportMask T)

theorem source3_valid : source3.Valid := by decide +kernel

def source3Sink : Sink source3 where
  node := ![(244389/1025),174,(50527/1025),(436797/1025),0]
  diag := ![(1/1025),1,(2/1025),(1/4100),0]
  gap := (1/8192)
  L := ![![1,0,0,0,0],![0,1,0,(-16384/8395775),0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(7167/4198400),(8191/4096),(15359/4198400),(8320442369/35248821760000),0]
theorem source3Sink_valid : source3Sink.Valid := by decide +kernel

def source3Branch : Branch source3 where
  invader := 1
  source := {
    node := ![(13427829/263681),0,(3092319/263681),(12245341/263681),(16721405/263681)]
    diag := ![1,0,2,(1/4),(1/2)]
    gap := (1/8)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(7/4),0,(15/4),(1/4),(3/4)] }
theorem source3Branch_valid : source3Branch.Valid := by decide +kernel

def source4Order : Fin 5 → Fin 6 := ![0,1,2,4,5]
def source4 : CertifiedFace.Input (Fin 5) where
  A i j := A (source4Order i) (source4Order j)
  r i := r (source4Order i)
  loser := 4
  cap := ![961446,61491,175,29240,3598]
  weight := ![(67612397513/742759368),1,(1679/174),(148599895/554712),0]
  loss := ![(1024/513),(-256/513),(16/513),(-64/513),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-3889/174),0,0],
    ![1,0,0,0,0],
    ![0,1,(1679/174),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-654873820337/247586456),0],
    ![(67612397513/742759368),0,0,(148599895/554712),0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(-3889/174),(-654873820337/247586456),0],
    ![(67612397513/742759368),0,(-3889/174),(148599895/554712),0],
    ![0,1,(1679/174),(-654873820337/247586456),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-149709319/69339)],
    ![1,0,0,0,0],
    ![0,(13519/87),0,0,(22684969/69339)],
    ![1,0,0,0,0],
    ![0,0,(-4793797741/138678),0,(-149709319/69339)],
    ![1,0,0,0,0],
    ![0,(-16/4609),(1/4609),0,(-256/4609)],
    ![1,0,0,0,0],
    ![0,0,0,(-64/513),(1/513)],
    ![(513/1025),0,0,(32/1025),(256/1025)],
    ![0,1,0,(-1024/513),(16/513)],
    ![(513/1025),0,0,(32/1025),(256/1025)],
    ![0,0,(16/513),(-64/513),(1/513)],
    ![(57133337965513/761328352200),0,(-26837297/178350),(152882917463/568579800),(-8208/1025)],
    ![0,(-256/267265),(16/267265),(-32832/267265),(513/267265)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30] : List Nat).contains (supportMask T)

theorem source4_valid : source4.Valid := by decide +kernel

def source4Sink : Sink source4 where
  node := ![(1469/57),(3890/513),(27022/513),(2431/57),0]
  diag := ![1,1,2,2,0]
  gap := (1/2)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![1,1,3,3,0]
theorem source4Sink_valid : source4Sink.Valid := by decide +kernel

def source4Branch : Branch source4 where
  invader := 1
  source := {
    node := ![(244389/1025),0,174,(50527/1025),(436797/1025)]
    diag := ![(1/1025),0,1,(2/1025),(1/4100)]
    gap := (1/8192)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,(-16384/8395775)],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(7167/4198400),0,(8191/4096),(15359/4198400),(8320442369/35248821760000)] }
theorem source4Branch_valid : source4Branch.Valid := by decide +kernel

def source5Order : Fin 5 → Fin 6 := ![0,1,2,3,4]
def source5 : CertifiedFace.Input (Fin 5) where
  A i j := A (source5Order i) (source5Order j)
  r i := r (source5Order i)
  loser := 4
  cap := ![961446,61491,175,1694,29240]
  weight := ![(1692/1339),1,(1679/174),1,0]
  loss := ![(-16/513),0,0,(-256/513),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-3889/174),0,0],
    ![1,0,0,0,0],
    ![0,1,(1679/174),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-25733/1339),0],
    ![(1692/1339),0,0,1,0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(-3889/174),(-25733/1339),0],
    ![(1692/1339),0,(-3889/174),1,0],
    ![0,1,(1679/174),(-25733/1339),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-54144/1339)],
    ![(910844/686907),0,0,0,(1024/513)],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(-3889/174),0,(-54144/1339)],
    ![(910844/686907),0,(-3889/174),0,(1024/513)],
    ![0,1,(1679/174),0,(-54144/1339)],
    ![(910844/686907),1,(1679/174),0,(1024/513)],
    ![0,0,0,(-25733/1339),(-54144/1339)],
    ![(-16/1025),0,0,(-256/1025),(513/1025)],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(-3889/174),(-25733/1339),(-54144/1339)],
    ![(-16/1025),0,0,(-256/1025),(513/1025)],
    ![0,1,(1679/174),(-25733/1339),(-54144/1339)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 18, 19, 25, 26, 27, 29] : List Nat).contains (supportMask T)

theorem source5_valid : source5.Valid := by decide +kernel

def source5Sink : Sink source5 where
  node := ![(2861/57),(3890/513),(27022/513),(4949/57),0]
  diag := ![1,1,2,(1/2),0]
  gap := (1/4)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(3/2),(3/2),(7/2),(1/2),0]
theorem source5Sink_valid : source5Sink.Valid := by decide +kernel

def source5Branch : Branch source5 where
  invader := 3
  source := {
    node := ![(1469/57),(3890/513),(27022/513),0,(2431/57)]
    diag := ![1,1,2,0,2]
    gap := (1/2)
    L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,1]]
    piv := ![1,1,3,0,3] }
theorem source5Branch_valid : source5Branch.Valid := by decide +kernel

def sourceCycle : CertifiedCycle.Packet 6 5 5 where
  A := A
  r := r
  q := ![1,1,4,5,100,13]
  node := ![![(2861/57),(3890/513),(27022/513),(4949/57),0,0],![(2861/57),11074,0,(4949/57),0,797],![(13427829/263681),0,0,(16721405/263681),(3092319/263681),(12245341/263681)],![(244389/1025),0,174,0,(50527/1025),(436797/1025)],![(1469/57),(3890/513),(27022/513),0,(2431/57),0]]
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
  cap := ![961446,61491,175,1694,29240,3598]
  facetOf := ![0,2,1,3,0,4]
theorem sourceGeometry_valid : sourceGeometry.Valid sourceCycle := by decide +kernel
theorem sourceCaps_strict : ∀ i, (sourceGeometry.ambient sourceCycle).capRate i < 0 := by decide +kernel
theorem sourceSeparated : CertifiedCycle.Geometry.Separated sourceCycle := by decide +kernel

def reduced1Order : Fin 4 → Fin 5 := ![0,2,4,1]
def reduced1 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced1Order i) (reduced1Order j)
  r i := reducedR (reduced1Order i)
  loser := 3
  cap := ![61491,(5006/57),3598,175]
  weight := ![1,1,(1679/797),0]
  loss := ![-16,0,-256,1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,1,0,0],
    ![1,0,0,0],
    ![0,0,(-11073/797),0],
    ![1,0,(1679/797),0],
    ![0,1,(-11073/797),0],
    ![0,0,0,0],
    ![0,0,0,(-52368/797)],
    ![(838685/408861),0,0,(-26864/408861)],
    ![0,1,0,(-52368/797)],
    ![(838685/408861),1,0,(-26864/408861)],
    ![0,0,(-11073/797),-288],
    ![(-16/4609),0,(-256/4609),(1/4609)],
    ![0,1,(-11073/797),-288],
    ![0,0,0,0]]
  reject T := ([1, 3, 13] : List Nat).contains (supportMask T)

theorem reduced1_valid : reduced1.Valid := by decide +kernel

def reduced1Sink : Sink reduced1 where
  node := ![11074,(4949/57),797,0]
  diag := ![(1/4097),(1/2),1,0]
  gap := (1/8192)
  L := ![![1,0,(-65536/4095),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(4095/16781312),(2101247/4096),(133127200769/68719472640),0]
theorem reduced1Sink_valid : reduced1Sink.Valid := by decide +kernel

def reduced1Branch : Branch reduced1 where
  invader := 2
  source := {
    node := ![(3890/513),(4949/57),0,(27022/513)]
    diag := ![1,(1/2),0,2]
    gap := (1/2)
    L := ![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,1]]
    piv := ![1,512,0,3] }
theorem reduced1Branch_valid : reduced1Branch.Valid := by decide +kernel

def reduced2Order : Fin 4 → Fin 5 := ![2,3,4,0]
def reduced2 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced2Order i) (reduced2Order j)
  r i := reducedR (reduced2Order i)
  loser := 3
  cap := ![(5006/57),(16888/171),3598,61491]
  weight := ![(110212/49493),(45372/19841),1,0]
  loss := ![(262144/263681),(-525312/263681),(16400/263681),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(29765932196/8837915517),0,0,0],
    ![0,(60597119884/8837915517),0,0],
    ![(-256/1025),(513/1025),0,0],
    ![0,0,(-343135/19841),0],
    ![(29765932196/8837915517),0,(-343135/19841),0],
    ![0,(-64/1025),(513/1025),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![0,0,0,1],
    ![0,0,0,1],
    ![(-256/1025),(513/1025),0,0],
    ![0,0,(-343135/19841),0],
    ![(29765932196/8837915517),0,(-343135/19841),0],
    ![0,(-64/1025),(513/1025),0],
    ![0,0,0,0]]
  reject T := ([3, 6, 8, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced2_valid : reduced2.Valid := by decide +kernel

def reduced2Sink : Sink reduced2 where
  node := ![(16721405/263681),(3092319/263681),(12245341/263681),0]
  diag := ![(1/2),2,(1/4),0]
  gap := (1/8)
  L := ![![1,(4096/2051),0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(2051/4),(55341/8204),(1/4),0]
theorem reduced2Sink_valid : reduced2Sink.Valid := by decide +kernel

def reduced2Branch : Branch reduced2 where
  invader := 1
  source := {
    node := ![(4949/57),0,797,11074]
    diag := ![(1/2),0,1,(1/4097)]
    gap := (1/8192)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,(-65536/4095),1]]
    piv := ![(2101247/4096),0,(133127200769/68719472640),(4095/16781312)] }
theorem reduced2Branch_valid : reduced2Branch.Valid := by decide +kernel

def reduced3Order : Fin 4 → Fin 5 := ![1,3,4,2]
def reduced3 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced3Order i) (reduced3Order j)
  r i := reducedR (reduced3Order i)
  loser := 3
  cap := ![175,(16888/171),3598,(5006/57)]
  weight := ![(55106/4959),(155584/19841),1,0]
  loss := ![(-131072/1025),(-1024/1025),(-8192/1025),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(-24238/4959),0,0,0],
    ![0,(81084416/10178433),0,0],
    ![(-24238/4959),(81084416/10178433),0,0],
    ![0,0,(-1224831/19841),0],
    ![(-97663897022/98391519),0,(-1224831/19841),0],
    ![0,(-64/1025),(513/1025),0],
    ![0,0,0,0],
    ![0,0,0,(39829504/10178433)],
    ![(-24238/4959),0,0,(39829504/10178433)],
    ![0,(513/1025),0,(-256/1025)],
    ![0,(513/1025),0,(-256/1025)],
    ![0,0,(-1224831/19841),(39829504/10178433)],
    ![(-97663897022/98391519),0,(-1224831/19841),(39829504/10178433)],
    ![0,(155584/19841),1,0],
    ![0,0,0,0]]
  reject T := ([6, 10, 11] : List Nat).contains (supportMask T)

theorem reduced3_valid : reduced3.Valid := by decide +kernel

def reduced3Sink : Sink reduced3 where
  node := ![174,(50527/1025),(436797/1025),0]
  diag := ![1,(2/1025),(1/4100),0]
  gap := (1/8192)
  L := ![![1,0,(-16384/8395775),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(8191/4096),(8403967/4198400),(8320442369/35248821760000),0]
theorem reduced3Sink_valid : reduced3Sink.Valid := by decide +kernel

def reduced3Branch : Branch reduced3 where
  invader := 0
  source := {
    node := ![0,(3092319/263681),(12245341/263681),(16721405/263681)]
    diag := ![0,2,(1/4),(1/2)]
    gap := (1/8)
    L := ![![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,(4096/2051),0,1]]
    piv := ![0,(55341/8204),(1/4),(2051/4)] }
theorem reduced3Branch_valid : reduced3Branch.Valid := by decide +kernel

def reduced4Order : Fin 4 → Fin 5 := ![0,1,3,4]
def reduced4 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced4Order i) (reduced4Order j)
  r i := reducedR (reduced4Order i)
  loser := 3
  cap := ![61491,175,(16888/171),3598]
  weight := ![1,(1679/174),(148599982/2458185),0]
  loss := ![(-256/513),(16/513),(-64/513),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(-3889/174),0,0],
    ![1,(1679/174),0,0],
    ![0,0,(148599982/2458185),0],
    ![1,0,0,0],
    ![0,(-3889/174),(148599982/2458185),0],
    ![0,0,0,0],
    ![0,0,0,(-1228130816/2458185)],
    ![(13519/87),0,0,(4883538704/2458185)],
    ![0,(-39410069807/4916370),0,(-1228130816/2458185)],
    ![(-16/4609),(1/4609),0,(-256/4609)],
    ![0,0,(-64/1025),(513/1025)],
    ![1,0,(-1024/1025),(8208/1025)],
    ![0,(-26837297/178350),(30966432598/503927925),(-8208/1025)],
    ![0,0,0,0]]
  reject T := ([1, 5, 11, 12, 13] : List Nat).contains (supportMask T)

theorem reduced4_valid : reduced4.Valid := by decide +kernel

def reduced4Sink : Sink reduced4 where
  node := ![(3890/513),(27022/513),(2431/57),0]
  diag := ![1,2,2,0]
  gap := (1/2)
  L := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![1,3,2051,0]
theorem reduced4Sink_valid : reduced4Sink.Valid := by decide +kernel

def reduced4Branch : Branch reduced4 where
  invader := 0
  source := {
    node := ![0,174,(50527/1025),(436797/1025)]
    diag := ![0,1,(2/1025),(1/4100)]
    gap := (1/8192)
    L := ![![0,0,0,0],![0,1,0,(-16384/8395775)],![0,0,1,0],![0,0,0,1]]
    piv := ![0,(8191/4096),(8403967/4198400),(8320442369/35248821760000)] }
theorem reduced4Branch_valid : reduced4Branch.Valid := by decide +kernel

def reduced5Order : Fin 4 → Fin 5 := ![0,1,2,3]
def reduced5 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced5Order i) (reduced5Order j)
  r i := reducedR (reduced5Order i)
  loser := 3
  cap := ![61491,175,(5006/57),(16888/171)]
  weight := ![1,(1679/174),1,0]
  loss := ![0,0,(-256/513),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(-3889/174),0,0],
    ![1,(1679/174),0,0],
    ![0,0,1,0],
    ![1,0,0,0],
    ![0,(-3889/174),1,0],
    ![0,0,0,0],
    ![0,0,0,(1024/513)],
    ![1,0,0,0],
    ![0,(-3889/174),0,(1024/513)],
    ![1,(1679/174),0,(1024/513)],
    ![0,0,(-256/1025),(513/1025)],
    ![1,0,0,0],
    ![0,0,(-256/1025),(513/1025)],
    ![0,0,0,0]]
  reject T := ([1, 5, 9, 12, 13, 14] : List Nat).contains (supportMask T)

theorem reduced5_valid : reduced5.Valid := by decide +kernel

def reduced5Sink : Sink reduced5 where
  node := ![(3890/513),(27022/513),(4949/57),0]
  diag := ![1,2,(1/2),0]
  gap := (1/2)
  L := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![1,3,512,0]
theorem reduced5Sink_valid : reduced5Sink.Valid := by decide +kernel

def reduced5Branch : Branch reduced5 where
  invader := 2
  source := {
    node := ![(3890/513),(27022/513),0,(2431/57)]
    diag := ![1,2,0,2]
    gap := (1/2)
    L := ![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,1]]
    piv := ![1,3,0,2051] }
theorem reduced5Branch_valid : reduced5Branch.Valid := by decide +kernel

def reducedCycle : CertifiedCycle.Packet 5 4 5 where
  A := reducedA
  r := reducedR
  q := ![1,4,5,100,13]
  node := ![![(3890/513),(27022/513),(4949/57),0,0],![11074,0,(4949/57),0,797],![0,0,(16721405/263681),(3092319/263681),(12245341/263681)],![0,174,0,(50527/1025),(436797/1025)],![(3890/513),(27022/513),0,(2431/57),0]]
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
  cap := ![61491,175,(5006/57),(16888/171),3598]
  facetOf := ![2,1,3,0,4]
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

end Maths.LotkaVolterraRelayReduction.Catalogue.SampleN1
