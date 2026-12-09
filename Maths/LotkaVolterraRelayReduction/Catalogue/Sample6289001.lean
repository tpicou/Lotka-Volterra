import Maths.LotkaVolterraRelayReduction.CatalogueInput

/-! Source and reduced cycle certificates for the original six-species witness manifest. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue.Sample6289001
open CertifiedFace
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A : Fin 6 → Fin 6 → ℚ := ![![-1,0,0,32,32,0],![8,-1,32,0,0,16],![0,-64,-1,0,0,0],![-16,0,0,-1,1,0],![-32,0,0,0,-1,16],![0,-1,2,0,-64,-1]]
def r : Fin 6 → ℚ := ![-793,-943,2641,632,1129,591]
def pivot : Fin 6 := 0
def keep : Fin 5 → Fin 6 := ![1,2,3,4,5]
def reducedA := schurA A pivot keep
def reducedR := schurR A r pivot keep

def source1Order : Fin 5 → Fin 6 := ![0,1,3,5,2]
def source1 : CertifiedFace.Input (Fin 5) where
  A i j := A (source1Order i) (source1Order j)
  r i := r (source1Order i)
  loser := 4
  cap := ![6108808,49048082,95779,5876,2642]
  weight := ![1,(513/8),32,(328319/4728),0]
  loss := ![(-512/8721),(-64/17),(-16384/8721),(-1024/17),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,1,0,0,0],
    ![(8/513),1,(256/513),0,0],
    ![0,0,0,(-4522609/4728),0],
    ![1,0,0,0,0],
    ![0,(513/8),0,(328319/4728),0],
    ![1,0,0,0,0],
    ![0,0,0,(-4522609/4728),0],
    ![0,0,0,(-4522609/4728),0],
    ![0,(513/8),0,(328319/4728),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-5179247/2364)],
    ![1,0,0,0,0],
    ![0,(110595853/1614612),0,0,(1641595/1614612)],
    ![1,0,0,0,0],
    ![0,0,0,0,(-5179247/2364)],
    ![0,0,0,0,(-5179247/2364)],
    ![0,(110595853/1614612),0,0,(1641595/1614612)],
    ![(221191706/207073989),(110595853/1614612),(7078134592/207073989),0,(1641595/1614612)],
    ![0,0,0,(-4522609/4728),-4104],
    ![1,0,0,0,0],
    ![0,(-64/4113),0,(-1024/4113),(17/4113)],
    ![1,0,0,0,0],
    ![0,0,0,(-4522609/4728),-4104],
    ![0,0,0,(-4522609/4728),-4104],
    ![0,(-64/4113),0,(-1024/4113),(17/4113)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 17, 19, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source1_valid : source1.Valid := by decide +kernel

def source1Sink : Sink source1 where
  node := ![(2159/57),(502513/969),(1480/57),(70166/969),0]
  diag := ![1,(1/1025),2,(16/1025),0]
  gap := (1/2048)
  L := ![![1,(-8192/2098175),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(2047/1024),(2079324161/2202244480000),(4095/1024),(31743/1049600),0]
theorem source1Sink_valid : source1Sink.Valid := by decide +kernel

def source1Branch : Branch source1 where
  invader := 3
  source := {
    node := ![(2159/57),(4780705/116793),(1480/57),0,(2485193/116793)]
    diag := ![1,(1/1025),2,0,(1/2050)]
    gap := (1/4096)
    L := ![![1,(-16384/4197375),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,1]]
    piv := ![(4095/2048),(12621703169/8811129600000),(8191/2048),0,(1023/2099200)] }
theorem source1Branch_valid : source1Branch.Valid := by decide +kernel

def source2Order : Fin 5 → Fin 6 := ![0,3,4,5,1]
def source2 : CertifiedFace.Input (Fin 5) where
  A i j := A (source2Order i) (source2Order j)
  r i := r (source2Order i)
  loser := 4
  cap := ![6108808,95779,95146,5876,49048082]
  weight := ![(308294097232/16362907119),(218314/21789),(6726/947),1,0]
  loss := ![(40968/527873),(1310976/527873),(-524800/527873),(49168/527873),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-1077940403170/1818100791),0,0,0],
    ![(315543462160/16362907119),(499277630/20634183),0,0,0],
    ![0,0,(-8865916157200/16362907119),0,0],
    ![(283277751280/16362907119),0,(250910320/20634183),0,0],
    ![0,(-1077940403170/1818100791),(-18567379785730/16362907119),0,0],
    ![(-32/2561),(-1024/2561),(513/2561),0,0],
    ![0,0,0,(-106669/947),0],
    ![1,0,0,0,0],
    ![0,(-1077940403170/1818100791),0,(-106669/947),0],
    ![(315543462160/16362907119),(499277630/20634183),0,(-106669/947),0],
    ![0,0,(-64/1025),(1/1025),0],
    ![(1025/2049),0,(32/2049),(512/2049),0],
    ![0,0,(-64/1025),(1/1025),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![(8/513),(256/513),0,0,1],
    ![0,0,0,0,1],
    ![(8/1025),0,(256/1025),0,1],
    ![0,0,0,0,1],
    ![(-32/2561),(-1024/2561),(513/2561),0,0],
    ![0,0,0,(-91517/16099),(107616/16099)],
    ![1,0,0,0,0],
    ![0,(-1077940403170/1818100791),0,(-91517/16099),(107616/16099)],
    ![(5393236316432/278169421023),(9657856798/350781111),0,(-91517/16099),(107616/16099)],
    ![0,0,(-64/1041),(1/1041),(-1/1041)],
    ![(136/1503),0,(-64/4509),(205/4509),(-205/4509)],
    ![0,0,(-64/1041),(1/1041),(-1/1041)],
    ![0,0,0,0,0]]
  reject T := ([1, 7, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 30] : List Nat).contains (supportMask T)

theorem source2_valid : source2.Valid := by decide +kernel

def source2Sink : Sink source2 where
  node := ![(20594215/527873),(8916609/527873),(4808313/527873),(4240911/527873),0]
  diag := ![236,470,236,58,0]
  gap := 1
  L := ![![1,(-16/235),0,0,0],![0,1,(-55225/109959),0,0],![0,0,1,(-1759344/6431245),0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![470,(219918/235),(25724980/109959),(620563914/6431245),0]
theorem source2Sink_valid : source2Sink.Valid := by decide +kernel

def source2Branch : Branch source2 where
  invader := 2
  source := {
    node := ![(2159/57),(1480/57),0,(70166/969),(502513/969)]
    diag := ![1,2,0,(16/1025),(1/1025)]
    gap := (1/2048)
    L := ![![1,0,0,0,(-8192/2098175)],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(2047/1024),(4095/1024),0,(31743/1049600),(2079324161/2202244480000)] }
theorem source2Branch_valid : source2Branch.Valid := by decide +kernel

def source3Order : Fin 5 → Fin 6 := ![0,2,4,5,3]
def source3 : CertifiedFace.Input (Fin 5) where
  A i j := A (source3Order i) (source3Order j)
  r i := r (source3Order i)
  loser := 4
  cap := ![6108808,2642,95146,5876,95779]
  weight := ![(95096/793),32,1,16,0]
  loss := ![(-16432/2049),(-16352/2049),(-511/2049),(-8176/2049),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-2230247/793),0,0],
    ![(71488376/812825),0,(2049/1025),0,0],
    ![0,0,(-2230247/793),0,0],
    ![(71488376/812825),0,(2049/1025),0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-64/1025),(1/1025),0],
    ![(1025/2049),0,(32/2049),(512/2049),0],
    ![0,(2/1025),(-64/1025),(1/1025),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-3043072/793)],
    ![(48809624/406809),0,0,0,(1024/513)],
    ![0,0,0,0,(-3043072/793)],
    ![(48809624/406809),0,0,0,(1024/513)],
    ![0,0,(-5273319/793),0,(-3043072/793)],
    ![(-32/2561),0,(513/2561),0,(-1024/2561)],
    ![0,0,(-5273319/793),0,(-3043072/793)],
    ![(-32/2561),0,(513/2561),0,(-1024/2561)],
    ![0,0,0,0,(-3043072/793)],
    ![(48809624/406809),0,0,0,(1024/513)],
    ![0,0,0,0,(-3043072/793)],
    ![(48809624/406809),0,0,0,(1024/513)],
    ![0,0,(-64/1025),(1/1025),0],
    ![(95096/793),0,1,16,0],
    ![0,(2/1025),(-64/1025),(1/1025),0],
    ![0,0,0,0,0]]
  reject T := ([1, 3, 9, 11, 12, 13, 14, 21, 23, 28, 30] : List Nat).contains (supportMask T)

theorem source3_valid : source3.Valid := by decide +kernel

def source3Sink : Sink source3 where
  node := ![(2230279/2049),2641,(120473/2049),(4323505/2049),0]
  diag := ![(1/17),1,(1/17),(1/68),0]
  gap := (1/128)
  L := ![![1,0,0,0,0],![0,1,0,(-32/2159),0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(111/1088),(127/64),(111/1088),(31361/2348992),0]
theorem source3Sink_valid : source3Sink.Valid := by decide +kernel

def source3Branch : Branch source3 where
  invader := 1
  source := {
    node := ![(20594215/527873),0,(4808313/527873),(4240911/527873),(8916609/527873)]
    diag := ![236,0,236,58,470]
    gap := 1
    L := ![![1,0,0,0,(-16/235)],![0,0,0,0,0],![0,0,1,(-1759344/6431245),0],![0,0,0,1,0],![0,0,(-55225/109959),0,1]]
    piv := ![470,0,(25724980/109959),(620563914/6431245),(219918/235)] }
theorem source3Branch_valid : source3Branch.Valid := by decide +kernel

def source4Order : Fin 5 → Fin 6 := ![0,1,2,4,5]
def source4 : CertifiedFace.Input (Fin 5) where
  A i j := A (source4Order i) (source4Order j)
  r i := r (source4Order i)
  loser := 4
  cap := ![6108808,49048082,2642,95146,5876]
  weight := ![(1472424280999/55462151966),(180400/45593),1,(1371783311/69939662),0]
  loss := ![(279688/140015),(-43/683),(-10/683),(-10944/140015),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-5727207/45593),0,0],
    ![1,0,0,0,0],
    ![0,(180400/45593),1,0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-46029752826345/55462151966),0],
    ![(1470711502503/55462151966),0,0,(1302667407/69939662),0],
    ![0,1,0,0,0],
    ![(8/1025),1,0,(256/1025),0],
    ![0,0,(-5727207/45593),(-46029752826345/55462151966),0],
    ![(1470711502503/55462151966),0,(-5727207/45593),(1302667407/69939662),0],
    ![0,(180400/45593),1,(-46029752826345/55462151966),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-13188135288/34969831)],
    ![1,0,0,0,0],
    ![0,(915563016/34969831),0,0,(1460872968/34969831)],
    ![1,0,0,0,0],
    ![0,0,(-30769038345/34969831),0,(-13188135288/34969831)],
    ![1,0,0,0,0],
    ![0,(-64/4113),(17/4113),0,(-1024/4113)],
    ![1,0,0,0,0],
    ![0,0,0,(-64/1025),(1/1025)],
    ![(1025/2049),0,0,(32/2049),(512/2049)],
    ![0,(1025/1041),0,(-1024/1041),(16/1041)],
    ![(4552/2505),(683/7515),0,(-256/7515),(6832/7515)],
    ![0,0,(2/1025),(-64/1025),(1/1025)],
    ![(-1991139931066483/37880649792778),0,(-6376667981/31140019),(1007771803013/47768789146),(-1232492800/31140019)],
    ![0,(-43/700763),(-10/700763),(-43712/700763),(683/700763)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30] : List Nat).contains (supportMask T)

theorem source4_valid : source4.Valid := by decide +kernel

def source4Sink : Sink source4 where
  node := ![(7067/205),(17188181/420045),(9295261/420045),(5301/205),0]
  diag := ![1,(1/1025),(1/2050),1,0]
  gap := (1/4096)
  L := ![![1,(-16384/4197375),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(4095/2048),(12621703169/8811129600000),(1023/2099200),(4095/2048),0]
theorem source4Sink_valid : source4Sink.Valid := by decide +kernel

def source4Branch : Branch source4 where
  invader := 1
  source := {
    node := ![(2230279/2049),0,2641,(120473/2049),(4323505/2049)]
    diag := ![(1/17),0,1,(1/17),(1/68)]
    gap := (1/128)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,(-32/2159)],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(111/1088),0,(127/64),(111/1088),(31361/2348992)] }
theorem source4Branch_valid : source4Branch.Valid := by decide +kernel

def source5Order : Fin 5 → Fin 6 := ![0,1,2,3,4]
def source5 : CertifiedFace.Input (Fin 5) where
  A i j := A (source5Order i) (source5Order j)
  r i := r (source5Order i)
  loser := 4
  cap := ![6108808,49048082,2642,95779,95146]
  weight := ![1,(513/8),(328319/21128),32,0]
  loss := ![(-32/513),0,0,(-1024/513),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-43026337/21128),0,0],
    ![1,0,0,0,0],
    ![0,(513/8),(328319/21128),0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,1,0,0,0],
    ![(8/513),1,0,(256/513),0],
    ![0,0,(-43026337/21128),0,0],
    ![0,0,(-43026337/21128),0,0],
    ![0,(513/8),(328319/21128),0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,-64],
    ![(2048/1025),0,0,0,(-64/1025)],
    ![0,1,0,0,0],
    ![(8/1025),1,0,0,(256/1025)],
    ![0,0,(-43026337/21128),0,-64],
    ![(2048/1025),0,(-43026337/21128),0,(-64/1025)],
    ![0,(513/8),(328319/21128),0,-64],
    ![(2561/1025),(513/8),(328319/21128),0,(16352/1025)],
    ![0,0,0,0,-64],
    ![(-32/2561),0,0,(-1024/2561),(513/2561)],
    ![0,1,0,0,0],
    ![(8/2561),1,0,(256/2561),(512/2561)],
    ![0,0,(-43026337/21128),0,-64],
    ![(-32/2561),0,0,(-1024/2561),(513/2561)],
    ![0,(513/8),(328319/21128),0,-64],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 18, 19, 25, 26, 27, 29] : List Nat).contains (supportMask T)

theorem source5_valid : source5.Valid := by decide +kernel

def source5Sink : Sink source5 where
  node := ![(2159/57),(4780705/116793),(2485193/116793),(1480/57),0]
  diag := ![1,(1/1025),(1/2050),2,0]
  gap := (1/4096)
  L := ![![1,(-16384/4197375),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(4095/2048),(12621703169/8811129600000),(1023/2099200),(8191/2048),0]
theorem source5Sink_valid : source5Sink.Valid := by decide +kernel

def source5Branch : Branch source5 where
  invader := 3
  source := {
    node := ![(7067/205),(17188181/420045),(9295261/420045),0,(5301/205)]
    diag := ![1,(1/1025),(1/2050),0,1]
    gap := (1/4096)
    L := ![![1,(-16384/4197375),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,1]]
    piv := ![(4095/2048),(12621703169/8811129600000),(1023/2099200),0,(4095/2048)] }
theorem source5Branch_valid : source5Branch.Valid := by decide +kernel

def sourceCycle : CertifiedCycle.Packet 6 5 5 where
  A := A
  r := r
  q := ![1,13262,2520,100000,71515,10022]
  node := ![![(2159/57),(4780705/116793),(2485193/116793),(1480/57),0,0],![(2159/57),(502513/969),0,(1480/57),0,(70166/969)],![(20594215/527873),0,0,(8916609/527873),(4808313/527873),(4240911/527873)],![(2230279/2049),0,2641,0,(120473/2049),(4323505/2049)],![(7067/205),(17188181/420045),(9295261/420045),0,(5301/205),0]]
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
  cap := ![6108808,49048082,2642,95779,95146,5876]
  facetOf := ![0,2,1,3,0,4]
theorem sourceGeometry_valid : sourceGeometry.Valid sourceCycle := by decide +kernel
theorem sourceCaps_strict : ∀ i, (sourceGeometry.ambient sourceCycle).capRate i < 0 := by decide +kernel
theorem sourceSeparated : CertifiedCycle.Geometry.Separated sourceCycle := by decide +kernel

def reduced1Order : Fin 4 → Fin 5 := ![0,2,4,1]
def reduced1 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced1Order i) (reduced1Order j)
  r i := reducedR (reduced1Order i)
  loser := 3
  cap := ![(12168649274/58425),(1537/57),5876,2642]
  weight := ![(513/256),1,(328567/151296),0]
  loss := ![(-64/17),(-16384/8721),(-1024/17),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,0,0,0],
    ![1,(256/513),0,0],
    ![0,0,(-4522361/151296),0],
    ![(513/256),0,(328567/151296),0],
    ![0,0,(-4522361/151296),0],
    ![0,0,0,0],
    ![0,0,0,(-5179495/75648)],
    ![(110601185/51667584),0,0,(1642835/51667584)],
    ![0,0,0,(-5179495/75648)],
    ![(110601185/51667584),(11642230/10898631),0,(1642835/51667584)],
    ![0,0,(-4522361/151296),(-513/4)],
    ![(-64/4113),0,(-1024/4113),(17/4113)],
    ![0,0,(-4522361/151296),(-513/4)],
    ![0,0,0,0]]
  reject T := ([1, 3, 13] : List Nat).contains (supportMask T)

theorem reduced1_valid : reduced1.Valid := by decide +kernel

def reduced1Sink : Sink reduced1 where
  node := ![(502513/969),(1480/57),(70166/969),0]
  diag := ![(1/1025),2,(16/1025),0]
  gap := (1/2048)
  L := ![![1,(-262144/1023),0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(1023/1049600),(2134595596289/1073740800),(31743/1049600),0]
theorem reduced1Sink_valid : reduced1Sink.Valid := by decide +kernel

def reduced1Branch : Branch reduced1 where
  invader := 2
  source := {
    node := ![(4780705/116793),(1480/57),0,(2485193/116793)]
    diag := ![(1/1025),2,0,(1/2050)]
    gap := (1/4096)
    L := ![![1,(-524288/3071),0,0],![0,1,0,0],![0,0,0,0],![0,0,0,1]]
    piv := ![(3071/2099200),(12953630791681/6446643200),0,(1023/2099200)] }
theorem reduced1Branch_valid : reduced1Branch.Valid := by decide +kernel

def reduced2Order : Fin 4 → Fin 5 := ![2,3,4,0]
def reduced2 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced2Order i) (reduced2Order j)
  r i := reducedR (reduced2Order i)
  loser := 3
  cap := ![(1537/57),(120522/1025),5876,(12168649274/58425)]
  weight := ![(218314/21789),(6726/947),1,0]
  loss := ![(1310976/527873),(-524800/527873),(49168/527873),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(499277630/20634183),0,0,0],
    ![0,(250910320/20634183),0,0],
    ![(-1024/2561),(513/2561),0,0],
    ![0,0,(-106669/947),0],
    ![(499277630/20634183),0,(-106669/947),0],
    ![0,(-64/2049),(1025/2049),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![(256/513),0,0,1],
    ![0,(256/1025),0,1],
    ![(-1024/2561),(513/2561),0,0],
    ![0,0,(-91517/16099),(107616/16099)],
    ![(9657856798/350781111),0,(-91517/16099),(107616/16099)],
    ![0,(-64/4509),(205/4509),(-205/4509)],
    ![0,0,0,0]]
  reject T := ([3, 6, 8, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced2_valid : reduced2.Valid := by decide +kernel

def reduced2Sink : Sink reduced2 where
  node := ![(8916609/527873),(4808313/527873),(4240911/527873),0]
  diag := ![470,236,58,0]
  gap := 1
  L := ![![1,(240917/241109),0,0],![0,1,(-3857744/141512551),0],![0,0,1,0],![0,0,0,0]]
  piv := ![482218,(566050204/241109),(15885535198/141512551),0]
theorem reduced2Sink_valid : reduced2Sink.Valid := by decide +kernel

def reduced2Branch : Branch reduced2 where
  invader := 1
  source := {
    node := ![(1480/57),0,(70166/969),(502513/969)]
    diag := ![2,0,(16/1025),(1/1025)]
    gap := (1/2048)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,0],![(-262144/1023),0,0,1]]
    piv := ![(2134595596289/1073740800),0,(31743/1049600),(1023/1049600)] }
theorem reduced2Branch_valid : reduced2Branch.Valid := by decide +kernel

def reduced3Order : Fin 4 → Fin 5 := ![1,3,4,2]
def reduced3 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced3Order i) (reduced3Order j)
  r i := reducedR (reduced3Order i)
  loser := 3
  cap := ![2642,(120522/1025),5876,(1537/57)]
  weight := ![1,(3403496448/68849741),(180400/72703),0]
  loss := ![(-16352/2049),(-511/2049),(-8176/2049),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(-288097/72703),0,0,0],
    ![0,(3414163456/68849741),0,0],
    ![(-288097/72703),(3414163456/68849741),0,0],
    ![0,0,(-54285104368/68849741),0],
    ![(-108843036595/68849741),0,(-54285104368/68849741),0],
    ![0,(-64/2049),(1025/2049),0],
    ![0,0,0,0],
    ![0,0,0,(6793723904/68849741)],
    ![(-288097/72703),0,0,(6793723904/68849741)],
    ![0,(513/2561),0,(-1024/2561)],
    ![0,(513/2561),0,(-1024/2561)],
    ![0,0,(-54285104368/68849741),(6793723904/68849741)],
    ![(-108843036595/68849741),0,(-54285104368/68849741),(6793723904/68849741)],
    ![0,(3403496448/68849741),(180400/72703),0],
    ![0,0,0,0]]
  reject T := ([6, 10, 11] : List Nat).contains (supportMask T)

theorem reduced3_valid : reduced3.Valid := by decide +kernel

def reduced3Sink : Sink reduced3 where
  node := ![2641,(120473/2049),(4323505/2049),0]
  diag := ![1,(1/17),(1/68),0]
  gap := (1/128)
  L := ![![1,0,(-32/2159),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(127/64),(131183/1088),(31361/2348992),0]
theorem reduced3Sink_valid : reduced3Sink.Valid := by decide +kernel

def reduced3Branch : Branch reduced3 where
  invader := 0
  source := {
    node := ![0,(4808313/527873),(4240911/527873),(8916609/527873)]
    diag := ![0,236,58,470]
    gap := 1
    L := ![![0,0,0,0],![0,1,(-3857744/141512551),0],![0,0,1,0],![0,(240917/241109),0,1]]
    piv := ![0,(566050204/241109),(15885535198/141512551),482218] }
theorem reduced3Branch_valid : reduced3Branch.Valid := by decide +kernel

def reduced4Order : Fin 4 → Fin 5 := ![0,1,3,4]
def reduced4 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced4Order i) (reduced4Order j)
  r i := reducedR (reduced4Order i)
  loser := 3
  cap := ![(12168649274/58425),2642,(120522/1025),5876]
  weight := ![(1025/256),(684151/676096),1,0]
  loss := ![(-43/683),(-10/683),(-10944/140015),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(-85940649/676096),0,0],
    ![(1025/256),(684151/676096),0,0],
    ![0,0,0,0],
    ![1,0,(256/1025),0],
    ![0,(-85940649/676096),0,0],
    ![0,0,0,0],
    ![0,0,0,(-1281/16)],
    ![(100622625/11493632),0,0,(2694348/44897)],
    ![0,(-194200521/676096),0,(-1281/16)],
    ![(-64/4113),(17/4113),0,(-1024/4113)],
    ![0,0,(-64/2049),(1025/2049)],
    ![(683/7515),0,(-256/7515),(6832/7515)],
    ![0,(-95686252867/461773568),(1708/683),(-437675/10928)],
    ![0,0,0,0]]
  reject T := ([1, 5, 11, 12, 13] : List Nat).contains (supportMask T)

theorem reduced4_valid : reduced4.Valid := by decide +kernel

def reduced4Sink : Sink reduced4 where
  node := ![(17188181/420045),(9295261/420045),(5301/205),0]
  diag := ![(1/1025),(1/2050),1,0]
  gap := (1/4096)
  L := ![![1,0,(-524288/3071),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(3071/2099200),(1023/2099200),(12940737505281/6446643200),0]
theorem reduced4Sink_valid : reduced4Sink.Valid := by decide +kernel

def reduced4Branch : Branch reduced4 where
  invader := 0
  source := {
    node := ![0,2641,(120473/2049),(4323505/2049)]
    diag := ![0,1,(1/17),(1/68)]
    gap := (1/128)
    L := ![![0,0,0,0],![0,1,0,(-32/2159)],![0,0,1,0],![0,0,0,1]]
    piv := ![0,(127/64),(131183/1088),(31361/2348992)] }
theorem reduced4Branch_valid : reduced4Branch.Valid := by decide +kernel

def reduced5Order : Fin 4 → Fin 5 := ![0,1,2,3]
def reduced5 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced5Order i) (reduced5Order j)
  r i := reducedR (reduced5Order i)
  loser := 3
  cap := ![(12168649274/58425),2642,(1537/57),(120522/1025)]
  weight := ![(150480/36479),1,(225280/109437),0]
  loss := ![0,0,(-1024/513),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(-4778881/36479),0,0],
    ![(150480/36479),1,0,0],
    ![0,0,0,0],
    ![1,0,(256/513),0],
    ![0,(-4778881/36479),0,0],
    ![0,0,0,0],
    ![0,0,0,(-90112/22434585)],
    ![1,0,0,(256/1025)],
    ![0,(-4778881/36479),0,(-90112/22434585)],
    ![(150480/36479),1,0,(23023616/22434585)],
    ![0,0,(-1024/2561),(513/2561)],
    ![1,0,(256/2561),(512/2561)],
    ![0,0,(-1024/2561),(513/2561)],
    ![0,0,0,0]]
  reject T := ([1, 5, 9, 12, 13, 14] : List Nat).contains (supportMask T)

theorem reduced5_valid : reduced5.Valid := by decide +kernel

def reduced5Sink : Sink reduced5 where
  node := ![(4780705/116793),(2485193/116793),(1480/57),0]
  diag := ![(1/1025),(1/2050),2,0]
  gap := (1/4096)
  L := ![![1,0,(-524288/3071),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(3071/2099200),(1023/2099200),(12953630791681/6446643200),0]
theorem reduced5Sink_valid : reduced5Sink.Valid := by decide +kernel

def reduced5Branch : Branch reduced5 where
  invader := 2
  source := {
    node := ![(17188181/420045),(9295261/420045),0,(5301/205)]
    diag := ![(1/1025),(1/2050),0,1]
    gap := (1/4096)
    L := ![![1,0,0,(-524288/3071)],![0,1,0,0],![0,0,0,0],![0,0,0,1]]
    piv := ![(3071/2099200),(1023/2099200),0,(12940737505281/6446643200)] }
theorem reduced5Branch_valid : reduced5Branch.Valid := by decide +kernel

def reducedCycle : CertifiedCycle.Packet 5 4 5 where
  A := reducedA
  r := reducedR
  q := ![13262,2520,100000,71515,10022]
  node := ![![(4780705/116793),(2485193/116793),(1480/57),0,0],![(502513/969),0,(1480/57),0,(70166/969)],![0,0,(8916609/527873),(4808313/527873),(4240911/527873)],![0,2641,0,(120473/2049),(4323505/2049)],![(17188181/420045),(9295261/420045),0,(5301/205),0]]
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
  cap := ![(12168649274/58425),2642,(1537/57),(120522/1025),5876]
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

end Maths.LotkaVolterraRelayReduction.Catalogue.Sample6289001
