import Maths.LotkaVolterraRelayReduction.CatalogueInput

/-! Source and reduced cycle certificates for the original six-species witness manifest. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue.Sample2088412
open CertifiedFace
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A : Fin 6 → Fin 6 → ℚ := ![![-1,0,0,16,32,0],![8,-1,32,0,0,16],![0,-16,-1,0,0,0],![-32,0,0,-1,4,0],![-16,0,0,0,-1,8],![0,-1,16,0,-64,-1]]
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
  cap := ![2832806,22723939,118654,3598,175]
  weight := ![1,(513/8),16,(327415/3188),0]
  loss := ![(-128/8721),(-16/17),(-2048/8721),(-256/17),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,1,0,0,0],
    ![(8/513),1,(128/513),0,0],
    ![0,0,0,(-2943473/3188),0],
    ![1,0,0,0,0],
    ![0,(513/8),0,(327415/3188),0],
    ![1,0,0,0,0],
    ![0,0,0,(-2943473/3188),0],
    ![0,0,0,(-2943473/3188),0],
    ![0,(513/8),0,(327415/3188),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-2945104/797)],
    ![1,0,0,0,0],
    ![0,(378037003/3270888),0,0,(1309660/408861)],
    ![1,0,0,0,0],
    ![0,0,0,0,(-2945104/797)],
    ![0,0,0,0,(-2945104/797)],
    ![0,(378037003/3270888),0,0,(1309660/408861)],
    ![(378037003/209745693),(378037003/3270888),(6048592048/209745693),0,(1309660/408861)],
    ![0,0,0,(-2943473/3188),-18468],
    ![1,0,0,0,0],
    ![0,(-16/4625),0,(-256/4625),(17/4625)],
    ![1,0,0,0,0],
    ![0,0,0,(-2943473/3188),-18468],
    ![0,0,0,(-2943473/3188),-18468],
    ![0,(-16/4625),0,(-256/4625),(17/4625)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 17, 19, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source1_valid : source1.Valid := by decide +kernel

def source1Sink : Sink source1 where
  node := ![(2861/57),(654106/969),(4949/57),(118187/969),0]
  diag := ![1,(1/1025),(1/2),(16/1025),0]
  gap := (1/2048)
  L := ![![1,(-8192/2098175),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(2047/1024),(2079324161/2202244480000),(1023/1024),(31743/1049600),0]
theorem source1Sink_valid : source1Sink.Valid := by decide +kernel

def source1Branch : Branch source1 where
  invader := 3
  source := {
    node := ![(2861/57),(244618/29241),(4949/57),0,(1174046/29241)]
    diag := ![1,(1/1025),(1/2),0,(2/1025)]
    gap := (1/2048)
    L := ![![1,(-8192/2098175),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,1]]
    piv := ![(2047/1024),(2079324161/2202244480000),(1023/1024),0,(3071/1049600)] }
theorem source1Branch_valid : source1Branch.Valid := by decide +kernel

def source2Order : Fin 5 → Fin 6 := ![0,3,4,5,1]
def source2 : CertifiedFace.Input (Fin 5) where
  A i j := A (source2Order i) (source2Order j)
  r i := r (source2Order i)
  loser := 4
  cap := ![2832806,118654,29240,3598,22723939]
  weight := ![(450757055876/121017223191),(110212/59217),(45372/19841),1,0]
  loss := ![(20488/264705),(327808/264705),(-174848/88235),(12976/88235),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-2328960371980/40339074397),0,0,0],
    ![(1378164945740/363051669573),(10582483340/3524773491),0,0,0],
    ![0,0,(-2434436954180/40339074397),0,0],
    ![(754029145100/363051669573),0,(21543689860/3524773491),0,0],
    ![0,(-2328960371980/40339074397),(-11750278442100/40339074397),0,0],
    ![(-16/2049),(-256/2049),(171/683),0,0],
    ![0,0,0,(-343135/19841),0],
    ![1,0,0,0,0],
    ![0,(-2328960371980/40339074397),0,(-343135/19841),0],
    ![(1378164945740/363051669573),(10582483340/3524773491),0,(-343135/19841),0],
    ![0,0,(-64/513),(1/513),0],
    ![(513/1025),0,(32/1025),(256/1025),0],
    ![0,0,(-64/513),(1/513),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![(8/513),(128/513),0,0,1],
    ![0,0,0,0,1],
    ![(8/513),0,(256/513),0,1],
    ![0,0,0,0,1],
    ![(-16/2049),(-256/2049),(171/683),0,0],
    ![0,0,0,(-25679/337297),(362976/337297)],
    ![1,0,0,0,0],
    ![0,(-2328960371980/40339074397),0,(-25679/337297),(362976/337297)],
    ![(2614708798892/685764264749),(21776839404/6657905483),0,(-25679/337297),(362976/337297)],
    ![0,0,(-64/529),(1/529),(-1/529)],
    ![(1016/11281),0,(-320/11281),(513/11281),(-513/11281)],
    ![0,0,(-64/529),(1/529),(-1/529)],
    ![0,0,0,0,0]]
  reject T := ([1, 7, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 30] : List Nat).contains (supportMask T)

theorem source2_valid : source2.Valid := by decide +kernel

def source2Sink : Sink source2 where
  node := ![(4621671/88235),(1122295/17647),(1030773/88235),(4353823/88235),0]
  diag := ![262,126,544,68,0]
  gap := 1
  L := ![![1,(-80/261),(160/261),0,0],![0,1,(-52972/26225),0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![522,(52450/261),(1833662/26225),134,0]
theorem source2Sink_valid : source2Sink.Valid := by decide +kernel

def source2Branch : Branch source2 where
  invader := 2
  source := {
    node := ![(2861/57),(4949/57),0,(118187/969),(654106/969)]
    diag := ![1,(1/2),0,(16/1025),(1/1025)]
    gap := (1/2048)
    L := ![![1,0,0,0,(-8192/2098175)],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(2047/1024),(1023/1024),0,(31743/1049600),(2079324161/2202244480000)] }
theorem source2Branch_valid : source2Branch.Valid := by decide +kernel

def source3Order : Fin 5 → Fin 6 := ![0,2,4,5,3]
def source3 : CertifiedFace.Input (Fin 5) where
  A i j := A (source3Order i) (source3Order j)
  r i := r (source3Order i)
  loser := 4
  cap := ![2832806,175,29240,3598,118654]
  weight := ![(29102/1339),128,1,8,0]
  loss := ![(-3296/205),(-26112/205),(-204/205),(-1632/205),1]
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
    ![0,0,(-2106885/1339),0,(-465632/1339)],
    ![(-16/2049),0,(171/683),0,(-256/2049)],
    ![0,0,(-2106885/1339),0,(-465632/1339)],
    ![(-16/2049),0,(171/683),0,(-256/2049)],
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
    node := ![(4621671/88235),0,(1030773/88235),(4353823/88235),(1122295/17647)]
    diag := ![262,0,544,68,126]
    gap := 1
    L := ![![1,0,(160/261),0,(-80/261)],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,(-52972/26225),0,1]]
    piv := ![522,0,(1833662/26225),134,(52450/261)] }
theorem source3Branch_valid : source3Branch.Valid := by decide +kernel

def source4Order : Fin 5 → Fin 6 := ![0,1,2,4,5]
def source4 : CertifiedFace.Input (Fin 5) where
  A i j := A (source4Order i) (source4Order j)
  r i := r (source4Order i)
  loser := 4
  cap := ![2832806,22723939,175,29240,3598]
  weight := ![(25380019913/1011338460),1,(83951/9918),(3647963279/49094100),0]
  loss := ![(523256/263169),(-257/513),(-16/513),(-98624/263169),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-233425/9918),0,0],
    ![1,0,0,0,0],
    ![0,1,(83951/9918),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-409451440927/561854700),0],
    ![(25364248553/1011338460),0,0,(3623464079/49094100),0],
    ![0,1,0,0,0],
    ![(8/513),1,0,(256/513),0],
    ![0,0,(-233425/9918),(-409451440927/561854700),0],
    ![(25364248553/1011338460),0,(-233425/9918),(3623464079/49094100),0],
    ![0,1,(83951/9918),(-409451440927/561854700),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-7492302958/12273525)],
    ![1,0,0,0,0],
    ![0,(539223899/12273525),0,0,(1135279426/12273525)],
    ![1,0,0,0,0],
    ![0,0,(-240331421531/24547050),0,(-7492302958/12273525)],
    ![1,0,0,0,0],
    ![0,(-16/4625),(17/4625),0,(-256/4625)],
    ![1,0,0,0,0],
    ![0,0,0,(-64/513),(1/513)],
    ![(513/1025),0,0,(32/1025),(256/1025)],
    ![0,(513/529),0,(-1024/529),(16/529)],
    ![(20488/11281),(1025/11281),0,(-768/11281),(10256/11281)],
    ![0,0,(16/513),(-64/513),(1/513)],
    ![(1058843608469/207324384300),0,(-1866764753/10165950),(151074665191/2012858100),(-10256/1025)],
    ![0,(-257/267281),(-16/267281),(-32832/267281),(513/267281)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30] : List Nat).contains (supportMask T)

theorem source4_valid : source4.Valid := by decide +kernel

def source4Sink : Sink source4 where
  node := ![(1469/57),(233482/29241),(1352222/29241),(2431/57),0]
  diag := ![1,(1/1025),(2/1025),2,0]
  gap := (1/2048)
  L := ![![1,(-8192/2098175),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(2047/1024),(2079324161/2202244480000),(3071/1049600),(4095/1024),0]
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
  cap := ![2832806,22723939,175,118654,29240]
  weight := ![1,(513/8),(327415/696),16,0]
  loss := ![(-16/513),0,0,(-256/513),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-1100777/696),0,0],
    ![1,0,0,0,0],
    ![0,(513/8),(327415/696),0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,1,0,0,0],
    ![(8/513),1,0,(128/513),0],
    ![0,0,(-1100777/696),0,0],
    ![0,0,(-1100777/696),0,0],
    ![0,(513/8),(327415/696),0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,-96],
    ![(512/171),0,0,0,(-32/171)],
    ![0,1,0,0,0],
    ![(8/513),1,0,0,(256/513)],
    ![0,0,(-1100777/696),0,-96],
    ![(512/171),0,(-1100777/696),0,(-32/171)],
    ![0,(513/8),(327415/696),0,-96],
    ![(683/171),(513/8),(327415/696),0,(5440/171)],
    ![0,0,0,0,-96],
    ![(-16/2049),0,0,(-256/2049),(171/683)],
    ![0,1,0,0,0],
    ![(8/2049),1,0,(128/2049),(256/683)],
    ![0,0,(-1100777/696),0,-96],
    ![(-16/2049),0,0,(-256/2049),(171/683)],
    ![0,(513/8),(327415/696),0,-96],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 18, 19, 25, 26, 27, 29] : List Nat).contains (supportMask T)

theorem source5_valid : source5.Valid := by decide +kernel

def source5Sink : Sink source5 where
  node := ![(2861/57),(244618/29241),(1174046/29241),(4949/57),0]
  diag := ![1,(1/1025),(2/1025),(1/2),0]
  gap := (1/2048)
  L := ![![1,(-8192/2098175),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(2047/1024),(2079324161/2202244480000),(3071/1049600),(1023/1024),0]
theorem source5Sink_valid : source5Sink.Valid := by decide +kernel

def source5Branch : Branch source5 where
  invader := 3
  source := {
    node := ![(1469/57),(233482/29241),(1352222/29241),0,(2431/57)]
    diag := ![1,(1/1025),(2/1025),0,2]
    gap := (1/2048)
    L := ![![1,(-8192/2098175),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,1]]
    piv := ![(2047/1024),(2079324161/2202244480000),(3071/1049600),0,(4095/1024)] }
theorem source5Branch_valid : source5Branch.Valid := by decide +kernel

def sourceCycle : CertifiedCycle.Packet 6 5 5 where
  A := A
  r := r
  q := ![1,5,7,20,100,23]
  node := ![![(2861/57),(244618/29241),(1174046/29241),(4949/57),0,0],![(2861/57),(654106/969),0,(4949/57),0,(118187/969)],![(4621671/88235),0,0,(1122295/17647),(1030773/88235),(4353823/88235)],![(244389/1025),0,174,0,(50527/1025),(436797/1025)],![(1469/57),(233482/29241),(1352222/29241),0,(2431/57),0]]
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
  cap := ![2832806,22723939,175,118654,29240,3598]
  facetOf := ![0,2,1,3,0,4]
theorem sourceGeometry_valid : sourceGeometry.Valid sourceCycle := by decide +kernel
theorem sourceCaps_strict : ∀ i, (sourceGeometry.ambient sourceCycle).capRate i < 0 := by decide +kernel
theorem sourceSeparated : CertifiedCycle.Geometry.Separated sourceCycle := by decide +kernel

def reduced1Order : Fin 4 → Fin 5 := ![0,2,4,1]
def reduced1 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced1Order i) (reduced1Order j)
  r i := reducedR (reduced1Order i)
  loser := 3
  cap := ![(14928841/171),(5006/57),3598,175]
  weight := ![(513/128),1,(327475/51008),0]
  loss := ![(-16/17),(-2048/8721),(-256/17),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,0,0,0],
    ![1,(128/513),0,0],
    ![0,0,(-2943413/51008),0],
    ![(513/128),0,(327475/51008),0],
    ![0,0,(-2943413/51008),0],
    ![0,0,0,0],
    ![0,0,0,(-184084/797)],
    ![(1/513),0,0,(32/513)],
    ![0,0,0,(-184084/797)],
    ![(378067843/52334208),(378067843/209745693),0,(327475/1635444)],
    ![0,0,(-2943413/51008),(-4617/4)],
    ![(-16/4625),0,(-256/4625),(17/4625)],
    ![0,0,(-2943413/51008),(-4617/4)],
    ![0,0,0,0]]
  reject T := ([1, 3, 9, 13] : List Nat).contains (supportMask T)

theorem reduced1_valid : reduced1.Valid := by decide +kernel

def reduced1Sink : Sink reduced1 where
  node := ![(654106/969),(4949/57),(118187/969),0]
  diag := ![(1/1025),(1/2),(16/1025),0]
  gap := (1/2048)
  L := ![![1,(-131072/1023),0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(1023/1049600),(533648112641/1073740800),(31743/1049600),0]
theorem reduced1Sink_valid : reduced1Sink.Valid := by decide +kernel

def reduced1Branch : Branch reduced1 where
  invader := 2
  source := {
    node := ![(244618/29241),(4949/57),0,(1174046/29241)]
    diag := ![(1/1025),(1/2),0,(2/1025)]
    gap := (1/2048)
    L := ![![1,(-131072/1023),0,0],![0,1,0,0],![0,0,0,0],![0,0,0,1]]
    piv := ![(1023/1049600),(533648112641/1073740800),0,(3071/1049600)] }
theorem reduced1Branch_valid : reduced1Branch.Valid := by decide +kernel

def reduced2Order : Fin 4 → Fin 5 := ![2,3,4,0]
def reduced2 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced2Order i) (reduced2Order j)
  r i := reducedR (reduced2Order i)
  loser := 3
  cap := ![(5006/57),(16888/171),3598,(14928841/171)]
  weight := ![(110212/59217),(45372/19841),1,0]
  loss := ![(327808/264705),(-174848/88235),(12976/88235),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(10582483340/3524773491),0,0,0],
    ![0,(21543689860/3524773491),0,0],
    ![(-256/2049),(171/683),0,0],
    ![0,0,(-343135/19841),0],
    ![(10582483340/3524773491),0,(-343135/19841),0],
    ![0,(-64/1025),(513/1025),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![(128/513),0,0,1],
    ![0,(256/513),0,1],
    ![(-256/2049),(171/683),0,0],
    ![0,0,(-25679/337297),(362976/337297)],
    ![(21776839404/6657905483),0,(-25679/337297),(362976/337297)],
    ![0,(-320/11281),(513/11281),(-513/11281)],
    ![0,0,0,0]]
  reject T := ([3, 6, 8, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced2_valid : reduced2.Valid := by decide +kernel

def reduced2Sink : Sink reduced2 where
  node := ![(1122295/17647),(1030773/88235),(4353823/88235),0]
  diag := ![126,544,68,0]
  gap := 1
  L := ![![1,(133892/64637),0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![129274,(222489126/64637),134,0]
theorem reduced2Sink_valid : reduced2Sink.Valid := by decide +kernel

def reduced2Branch : Branch reduced2 where
  invader := 1
  source := {
    node := ![(4949/57),0,(118187/969),(654106/969)]
    diag := ![(1/2),0,(16/1025),(1/1025)]
    gap := (1/2048)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,0],![(-131072/1023),0,0,1]]
    piv := ![(533648112641/1073740800),0,(31743/1049600),(1023/1049600)] }
theorem reduced2Branch_valid : reduced2Branch.Valid := by decide +kernel

def reduced3Order : Fin 4 → Fin 5 := ![1,3,4,2]
def reduced3 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced3Order i) (reduced3Order j)
  r i := reducedR (reduced3Order i)
  loser := 3
  cap := ![175,(16888/171),3598,(5006/57)]
  weight := ![(55106/4959),(155584/19841),1,0]
  loss := ![(-26112/205),(-204/205),(-1632/205),1]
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
    ![0,(171/683),0,(-256/2049)],
    ![0,(171/683),0,(-256/2049)],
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
    node := ![0,(1030773/88235),(4353823/88235),(1122295/17647)]
    diag := ![0,544,68,126]
    gap := 1
    L := ![![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,(133892/64637),0,1]]
    piv := ![0,(222489126/64637),134,129274] }
theorem reduced3Branch_valid : reduced3Branch.Valid := by decide +kernel

def reduced4Order : Fin 4 → Fin 5 := ![0,1,3,4]
def reduced4 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced4Order i) (reduced4Order j)
  r i := reducedR (reduced4Order i)
  loser := 3
  cap := ![(14928841/171),175,(16888/171),3598]
  weight := ![(10939/3411),(350048/3411),1,0]
  loss := ![(-257/513),(-16/513),(-98624/263169),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,0,0,0],
    ![(1/513),(32/513),0,0],
    ![0,0,(-1050541/1749843),0],
    ![1,0,(256/513),0],
    ![0,0,(-1050541/1749843),0],
    ![0,0,0,0],
    ![0,0,0,(-202312/3411)],
    ![(5814019/57987),0,0,(89585000/57987)],
    ![0,(-3236992/3411),0,(-202312/3411)],
    ![(-16/4625),(17/4625),0,(-256/4625)],
    ![0,0,(-64/1025),(513/1025)],
    ![(1025/11281),0,(-768/11281),(10256/11281)],
    ![0,(-1795046144/3496275),(3965809/1165425),(-112190384/3496275)],
    ![0,0,0,0]]
  reject T := ([1, 3, 5, 11, 12, 13] : List Nat).contains (supportMask T)

theorem reduced4_valid : reduced4.Valid := by decide +kernel

def reduced4Sink : Sink reduced4 where
  node := ![(233482/29241),(1352222/29241),(2431/57),0]
  diag := ![(1/1025),(2/1025),2,0]
  gap := (1/2048)
  L := ![![1,0,(-262144/1023),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(1023/1049600),(3071/1049600),(2134595596289/1073740800),0]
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
  cap := ![(14928841/171),175,(5006/57),(16888/171)]
  weight := ![(22270/3411),(712640/3411),1,0]
  loss := ![0,0,(-256/513),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,0,0,0],
    ![(1/513),(32/513),0,0],
    ![0,0,(-1100717/1749843),0],
    ![1,0,(128/513),0],
    ![0,0,(-1100717/1749843),0],
    ![0,0,0,0],
    ![0,0,0,(-2221900/1749843)],
    ![1,0,0,(256/513)],
    ![0,0,0,(-2221900/1749843)],
    ![(22270/3411),(712640/3411),0,(340/171)],
    ![0,0,(-256/2049),(171/683)],
    ![1,0,(128/2049),(256/683)],
    ![0,0,(-256/2049),(171/683)],
    ![0,0,0,0]]
  reject T := ([1, 3, 5, 9, 12, 13, 14] : List Nat).contains (supportMask T)

theorem reduced5_valid : reduced5.Valid := by decide +kernel

def reduced5Sink : Sink reduced5 where
  node := ![(244618/29241),(1174046/29241),(4949/57),0]
  diag := ![(1/1025),(2/1025),(1/2),0]
  gap := (1/2048)
  L := ![![1,0,(-131072/1023),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(1023/1049600),(3071/1049600),(533648112641/1073740800),0]
theorem reduced5Sink_valid : reduced5Sink.Valid := by decide +kernel

def reduced5Branch : Branch reduced5 where
  invader := 2
  source := {
    node := ![(233482/29241),(1352222/29241),0,(2431/57)]
    diag := ![(1/1025),(2/1025),0,2]
    gap := (1/2048)
    L := ![![1,0,0,(-262144/1023)],![0,1,0,0],![0,0,0,0],![0,0,0,1]]
    piv := ![(1023/1049600),(3071/1049600),0,(2134595596289/1073740800)] }
theorem reduced5Branch_valid : reduced5Branch.Valid := by decide +kernel

def reducedCycle : CertifiedCycle.Packet 5 4 5 where
  A := reducedA
  r := reducedR
  q := ![5,7,20,100,23]
  node := ![![(244618/29241),(1174046/29241),(4949/57),0,0],![(654106/969),0,(4949/57),0,(118187/969)],![0,0,(1122295/17647),(1030773/88235),(4353823/88235)],![0,174,0,(50527/1025),(436797/1025)],![(233482/29241),(1352222/29241),0,(2431/57),0]]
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
  cap := ![(14928841/171),175,(5006/57),(16888/171),3598]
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

end Maths.LotkaVolterraRelayReduction.Catalogue.Sample2088412
