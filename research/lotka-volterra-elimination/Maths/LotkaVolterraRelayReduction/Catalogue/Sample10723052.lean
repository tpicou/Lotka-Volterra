import Maths.LotkaVolterraRelayReduction.CatalogueInput

/-! Source and reduced cycle certificates for the original six-species witness manifest. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue.Sample10723052
open CertifiedFace
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A : Fin 6 → Fin 6 → ℚ := ![![-1,0,4,0,2,0],![8,-1,0,32,0,64],![-64,0,-1,0,0,0],![0,0,0,-1,-64,8],![-64,0,0,1,-1,0],![-2,-64,2,-1,-4,-1]]
def r : Fin 6 → ℚ := ![-64,-6200,2699,1539,2660,3892]
def pivot : Fin 6 := 0
def keep : Fin 5 → Fin 6 := ![1,2,3,4,5]
def reducedA := schurA A pivot keep
def reducedR := schurR A r pivot keep

def source1Order : Fin 5 → Fin 6 := ![0,2,3,4,1]
def source1 : CertifiedFace.Input (Fin 5) where
  A i j := A (source1Order i) (source1Order j)
  r i := r (source1Order i)
  loser := 4
  cap := ![167827,2700,75884,78545,4359457]
  weight := ![(56749937/62864),(77994/3929),1,1,0]
  loss := ![(43864/5611),(175456/5611),(4112/5611),(-175440/5611),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-56437961/15716),0,0,0],
    ![(14588757105/16156048),(21050282/1009753),0,0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-56437961/15716),0,0,0],
    ![(14588757105/16156048),(21050282/1009753),0,0,0],
    ![0,0,0,(-54706857/31432),0],
    ![(166118995/188592),0,0,(249803/11787),0],
    ![0,(-56437961/15716),0,(-54706857/31432),0],
    ![(-64/385),(-256/385),0,(257/385),0],
    ![0,0,(1/65),(-64/65),0],
    ![(4096/193),0,(129/193),(-64/193),0],
    ![0,0,(1/65),(-64/65),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![(8/257),(32/257),0,0,1],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-56437961/15716),0,0,0],
    ![(14588757105/16156048),(21050282/1009753),0,0,0],
    ![0,0,0,0,1],
    ![(8/129),0,0,(16/129),1],
    ![0,0,0,0,1],
    ![(-64/385),(-256/385),0,(257/385),0],
    ![0,0,(1/65),(-64/65),0],
    ![(4096/193),0,(129/193),(-64/193),0],
    ![0,0,(1/65),(-64/65),0],
    ![0,0,0,0,0]]
  reject T := ([1, 5, 11, 12, 13, 14, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 29, 30] : List Nat).contains (supportMask T)

theorem source1_valid : source1.Valid := by decide +kernel

def source1Sink : Sink source1 where
  node := ![(235326/5611),(83225/5611),(266369/5611),(130765/5611),0]
  diag := ![1,(1/16),(1/2048),(1/32),0]
  gap := (1/4096)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(4095/2048),(255/2048),(1/2048),(127/2048),0]
theorem source1Sink_valid : source1Sink.Valid := by decide +kernel

def source1Branch : Branch source1 where
  invader := 3
  source := {
    node := ![(10732/257),(6795/257),1539,0,(11149192/257)]
    diag := ![1,(1/16),1,0,(1/16385)]
    gap := (1/32768)
    L := ![![1,0,0,0,(-131072/536887295)],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,(-281483566120960/8778644684801),0,1]]
    piv := ![(32767/16384),(2047/16384),(278642926010040319/143829314515779584),0,(8778644684801/144128382215372800)] }
theorem source1Branch_valid : source1Branch.Valid := by decide +kernel

def source2Order : Fin 5 → Fin 6 := ![0,3,4,5,2]
def source2 : CertifiedFace.Input (Fin 5) where
  A i j := A (source2Order i) (source2Order j)
  r i := r (source2Order i)
  loser := 4
  cap := ![167827,75884,78545,9293,2700]
  weight := ![(28307/32),1,9,8,0]
  loss := ![(-6720/1289),(-128/1289),(-1152/1289),(-1024/1289),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-26627/16),0,0],
    ![(3455507/4128),0,(1289/129),0,0],
    ![0,(1/65),(-64/65),0,0],
    ![(4096/193),(129/193),(-64/193),0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,0,-4,1,0],
    ![(3455507/4128),0,(1289/129),0,0],
    ![0,(1/105),(-32/35),(8/105),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-28435/8)],
    ![(7326611/8224),0,0,0,(2352/257)],
    ![0,0,0,0,(-28435/8)],
    ![(7326611/8224),0,0,0,(2352/257)],
    ![0,0,(-26627/16),0,(-28435/8)],
    ![(-64/385),0,(257/385),0,(-256/385)],
    ![0,(1/65),(-64/65),0,0],
    ![(479637971/538656),(30217/16833),(30217/16833),0,(123952/16833)],
    ![0,0,0,0,(-28435/8)],
    ![(7326611/8224),0,0,0,(2352/257)],
    ![0,0,0,0,(-28435/8)],
    ![(7326611/8224),0,0,0,(2352/257)],
    ![0,0,-4,1,2],
    ![(-64/385),0,(257/385),0,(-256/385)],
    ![0,(1/105),(-32/35),(8/105),(16/105)],
    ![0,0,0,0,0]]
  reject T := ([1, 3, 6, 7, 9, 11, 12, 14, 21, 22, 28, 29, 30] : List Nat).contains (supportMask T)

theorem source2_valid : source2.Valid := by decide +kernel

def source2Sink : Sink source2 where
  node := ![(106510/1289),(3482403/1289),(94503/1289),(943353/1289),0]
  diag := ![96340,52,3133,475,0]
  gap := 1
  L := ![![1,0,(3916/96339),(475/96339),0],![0,1,(65/34),(59/102),0],![0,0,1,(336914855/1073765543),0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![192678,102,(63162679/11334),(19743597179510/54762042693),0]
theorem source2Sink_valid : source2Sink.Valid := by decide +kernel

def source2Branch : Branch source2 where
  invader := 3
  source := {
    node := ![(235326/5611),(266369/5611),(130765/5611),0,(83225/5611)]
    diag := ![1,(1/2048),(1/32),0,(1/16)]
    gap := (1/4096)
    L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,1]]
    piv := ![(4095/2048),(1/2048),(127/2048),0,(255/2048)] }
theorem source2Branch_valid : source2Branch.Valid := by decide +kernel

def source3Order : Fin 5 → Fin 6 := ![0,1,4,5,3]
def source3 : CertifiedFace.Input (Fin 5) where
  A i j := A (source3Order i) (source3Order j)
  r i := r (source3Order i)
  loser := 4
  cap := ![167827,4359457,78545,9293,75884]
  weight := ![(760535/232266),1,(2086331241451/1950569868),(252627/154844),0]
  loss := ![(16779248/528513),(-512/4097),(-270464/528513),(8/4097),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(695428888289/650189956),0,0],
    ![0,0,(695428888289/650189956),0,0],
    ![0,1,0,0,0],
    ![(8/129),1,(16/129),0,0],
    ![0,0,0,(-9657389/154844),0],
    ![1,0,0,0,0],
    ![0,1,0,(252627/154844),0],
    ![1,0,0,0,0],
    ![0,0,-4,1,0],
    ![(-1226488403/9987438),0,(90034737600569/83874504324),(-9657389/154844),0],
    ![0,(1/4097),(-256/4097),(64/4097),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-536391783727/487642467)],
    ![1,0,0,0,0],
    ![0,(4080743/38711),0,0,(1108572042545/487642467)],
    ![1,0,0,0,0],
    ![0,0,(-64/65),0,(1/65)],
    ![(4096/193),0,(-64/193),0,(129/193)],
    ![0,1,(-2048/65),0,(32/65)],
    ![(131592/193),1,(-2032/193),0,(4144/193)],
    ![0,0,0,(-17286191208497/17555128812),(-2023913005675/17555128812)],
    ![1,0,0,0,0],
    ![0,(-64/20489),0,(1/20489),(-2049/20489)],
    ![1,0,0,0,0],
    ![0,0,(-32/35),(8/105),(1/105)],
    ![(14252937919/299390874),0,(2689998779941763/2514284559852),(-6720385173/199593916),(4624/1289)],
    ![0,(-512/282729),(-262240/282729),(8/282729),(4097/282729)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 12, 14, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30] : List Nat).contains (supportMask T)

theorem source3_valid : source3.Valid := by decide +kernel

def source3Sink : Sink source3 where
  node := ![(1752/43),(9657432/176171),(2252/43),(379540/4097),0]
  diag := ![1,(1/8193),(1/32),(1/8193),0]
  gap := (1/16384)
  L := ![![1,(-65536/134225919),0,(16384/134225919),0],![0,1,0,(1073741824/1095149535233),0],![0,0,1,(32768/4186623),0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(16383/8192),(1095149535233/9008848522174464),(511/8192),(36370443486586642349569/307730240799268392031739904),0]
theorem source3Sink_valid : source3Sink.Valid := by decide +kernel

def source3Branch : Branch source3 where
  invader := 1
  source := {
    node := ![(106510/1289),0,(94503/1289),(943353/1289),(3482403/1289)]
    diag := ![96340,0,3133,475,52]
    gap := 1
    L := ![![1,0,(3916/96339),(475/96339),0],![0,0,0,0,0],![0,0,1,(336914855/1073765543),0],![0,0,0,1,0],![0,0,(65/34),(59/102),1]]
    piv := ![192678,0,(63162679/11334),(19743597179510/54762042693),102] }
theorem source3Branch_valid : source3Branch.Valid := by decide +kernel

def source4Order : Fin 5 → Fin 6 := ![0,1,2,5,4]
def source4 : CertifiedFace.Input (Fin 5) where
  A i j := A (source4Order i) (source4Order j)
  r i := r (source4Order i)
  loser := 4
  cap := ![167827,4359457,2700,9293,78545]
  weight := ![(1417832234081/7798043460),1,(8612758973/1949510865),(1507801/992370),0]
  loss := ![(-64/257),0,(-256/257),0,1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-1415143625237/1949510865),0,0],
    ![(1423582797061/7798043460),0,(8439171824/1949510865),0,0],
    ![0,1,0,0,0],
    ![(8/257),1,(32/257),0,0],
    ![0,0,0,(-62003879/992370),0],
    ![1,0,0,0,0],
    ![0,1,0,(1507801/992370),0],
    ![1,0,0,0,0],
    ![0,0,(-552918955276/649836955),(-62003879/992370),0],
    ![(429200221398337/2004097169220),0,(2899706880541/501024292305),(-62003879/992370),0],
    ![0,1,(-469739825036/649836955),(1507801/992370),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-92942375571/259934782)],
    ![(4951268105/27361556),0,0,0,(565859212/129967391)],
    ![0,1,0,0,0],
    ![(8/129),1,0,0,(16/129)],
    ![0,0,(-1415143625237/1949510865),0,(-92942375571/259934782)],
    ![(-64/385),0,(-256/385),0,(257/385)],
    ![0,1,0,0,0],
    ![(8/385),1,(32/385),0,(16/385)],
    ![0,0,0,1,-4],
    ![(58277845660097/1005947606340),0,0,(-62003879/992370),(2069390537584/251486901585)],
    ![0,(1/4097),0,(64/4097),(-256/4097)],
    ![(185105224493537/1005947606340),1,0,(1507801/992370),(1102433148544/251486901585)],
    ![0,0,2,1,-4],
    ![(-64/385),0,(-256/385),0,(257/385)],
    ![0,(1/4097),(128/4097),(64/4097),(-256/4097)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 18, 19, 21, 22, 23, 24, 26, 28, 29, 30] : List Nat).contains (supportMask T)

theorem source4_valid : source4.Valid := by decide +kernel

def source4Sink : Sink source4 where
  node := ![(10732/257),(62004136/1052929),(6795/257),(97475186/1052929),0]
  diag := ![1,(1/1025),(1/16),(1/1025),0]
  gap := (1/2048)
  L := ![![1,(-8192/2098175),0,(2048/2098175),0],![0,1,0,(16777216/2079324161),0],![0,0,1,(-2048/130175),0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(2047/1024),(2079324161/2202244480000),(127/1024),(267621702159300481/284101553382020480000),0]
theorem source4Sink_valid : source4Sink.Valid := by decide +kernel

def source4Branch : Branch source4 where
  invader := 2
  source := {
    node := ![(1752/43),(9657432/176171),0,(379540/4097),(2252/43)]
    diag := ![1,(1/8193),0,(1/8193),(1/32)]
    gap := (1/16384)
    L := ![![1,(-65536/134225919),0,(16384/134225919),0],![0,1,0,(1073741824/1095149535233),0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,(32768/4186623),1]]
    piv := ![(16383/8192),(1095149535233/9008848522174464),0,(36370443486586642349569/307730240799268392031739904),(511/8192)] }
theorem source4Branch_valid : source4Branch.Valid := by decide +kernel

def source5Order : Fin 5 → Fin 6 := ![0,1,2,3,5]
def source5 : CertifiedFace.Input (Fin 5) where
  A i j := A (source5Order i) (source5Order j)
  r i := r (source5Order i)
  loser := 4
  cap := ![167827,4359457,2700,75884,9293]
  weight := ![1,(257/8),4,(188444/1539),0]
  loss := ![(-642/257),-64,(-2054/257),-2049,1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,0],
    ![0,0,0,0,0],
    ![0,1,0,0,0],
    ![(8/257),1,(32/257),0,0],
    ![0,0,0,(-1393648/1539),0],
    ![1,0,0,0,0],
    ![0,(257/8),0,(188444/1539),0],
    ![1,0,0,0,0],
    ![0,0,0,(-1393648/1539),0],
    ![0,0,0,(-1393648/1539),0],
    ![0,(257/8),0,(188444/1539),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-4671736/1539)],
    ![1,0,0,0,0],
    ![0,(2392324355/50442264),0,0,(-1507552/6305283)],
    ![1,0,0,0,0],
    ![0,0,(-9343472/1539),0,(-4671736/1539)],
    ![(607325680/395523),0,(9343472/131841),0,(-4671736/1539)],
    ![0,(2392324355/50442264),(-3015104/6305283),0,(-1507552/6305283)],
    ![(862768705/540152577),(2392324355/50442264),(9578342732/1620457731),0,(-1507552/6305283)],
    ![0,0,0,(364232/1539),(-10280/9)],
    ![1,0,0,0,0],
    ![0,(-64/20489),0,(-2049/20489),(1/20489)],
    ![1,0,0,0,0],
    ![0,0,(-20560/9),(364232/1539),(-10280/9)],
    ![(5200/9),0,(80/3),(364232/1539),(-10280/9)],
    ![0,(-64/20489),(2/20489),(-2049/20489),(1/20489)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 17, 19, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source5_valid : source5.Valid := by decide +kernel

def source5Sink : Sink source5 where
  node := ![(10732/257),(11149192/257),(6795/257),1539,0]
  diag := ![1,(1/16385),(1/16),1,0]
  gap := (1/32768)
  L := ![![1,(-131072/536887295),0,0,0],![0,1,0,(-281483566120960/8778644684801),0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(32767/16384),(8778644684801/144128382215372800),(2047/16384),(278642926010040319/143829314515779584),0]
theorem source5Sink_valid : source5Sink.Valid := by decide +kernel

def source5Branch : Branch source5 where
  invader := 3
  source := {
    node := ![(10732/257),(62004136/1052929),(6795/257),0,(97475186/1052929)]
    diag := ![1,(1/1025),(1/16),0,(1/1025)]
    gap := (1/2048)
    L := ![![1,(-8192/2098175),0,0,(2048/2098175)],![0,1,0,0,(16777216/2079324161)],![0,0,1,0,(-2048/130175)],![0,0,0,0,0],![0,0,0,0,1]]
    piv := ![(2047/1024),(2079324161/2202244480000),(127/1024),0,(267621702159300481/284101553382020480000)] }
theorem source5Branch_valid : source5Branch.Valid := by decide +kernel

def sourceCycle : CertifiedCycle.Packet 6 5 5 where
  A := A
  r := r
  q := ![1,68,3420,368,100000,74]
  node := ![![(10732/257),(11149192/257),(6795/257),1539,0,0],![(235326/5611),0,(83225/5611),(266369/5611),(130765/5611),0],![(106510/1289),0,0,(3482403/1289),(94503/1289),(943353/1289)],![(1752/43),(9657432/176171),0,0,(2252/43),(379540/4097)],![(10732/257),(62004136/1052929),(6795/257),0,0,(97475186/1052929)]]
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
  cap := ![167827,4359457,2700,75884,78545,9293]
  facetOf := ![0,1,2,3,4,0]
theorem sourceGeometry_valid : sourceGeometry.Valid sourceCycle := by decide +kernel
theorem sourceCaps_strict : ∀ i, (sourceGeometry.ambient sourceCycle).capRate i < 0 := by decide +kernel
theorem sourceSeparated : CertifiedCycle.Geometry.Separated sourceCycle := by decide +kernel

def reduced1Order : Fin 4 → Fin 5 := ![1,2,3,0]
def reduced1 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced1Order i) (reduced1Order j)
  r i := reducedR (reduced1Order i)
  loser := 3
  cap := ![(7052/257),33708,(40465/129),(44265420953/33153)]
  weight := ![(77994/3929),1,(197633/1614),0]
  loss := ![(175456/5611),(4112/5611),(-175440/5611),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(449680486/3170703),0,0,0],
    ![0,(-196019/1614),0,0],
    ![(449680486/3170703),(-196019/1614),0,0],
    ![0,0,(301517555/2113802),0],
    ![(-256/385),0,(257/385),0],
    ![0,(129/193),(-64/193),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![(32/257),0,0,1],
    ![0,(-196019/1614),0,0],
    ![(449680486/3170703),(-196019/1614),0,0],
    ![0,0,(16/129),1],
    ![(-256/385),0,(257/385),0],
    ![0,(129/193),(-64/193),0],
    ![0,0,0,0]]
  reject T := ([5, 6, 8, 9, 12, 13, 14] : List Nat).contains (supportMask T)

theorem reduced1_valid : reduced1.Valid := by decide +kernel

def reduced1Sink : Sink reduced1 where
  node := ![(83225/5611),(266369/5611),(130765/5611),0]
  diag := ![(1/16),(1/2048),(1/32),0]
  gap := (1/4096)
  L := ![![1,0,(32768/65791),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(65791/2048),(1/2048),(12533377/134739968),0]
theorem reduced1Sink_valid : reduced1Sink.Valid := by decide +kernel

def reduced1Branch : Branch reduced1 where
  invader := 2
  source := {
    node := ![(6795/257),1539,0,(11149192/257)]
    diag := ![(1/16),1,0,(1/16385)]
    gap := (1/32768)
    L := ![![1,(-274877906944/141012097300481),0,0],![0,1,0,0],![0,0,0,0],![(-524288/16383),(-524288/16383),0,1]]
    piv := ![(141012097300481/4398046494720),(4475865529093490687/2310342202171080704),0,(16383/268451840)] }
theorem reduced1Branch_valid : reduced1Branch.Valid := by decide +kernel

def reduced2Order : Fin 4 → Fin 5 := ![2,3,4,1]
def reduced2 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced2Order i) (reduced2Order j)
  r i := reducedR (reduced2Order i)
  loser := 3
  cap := ![33708,(40465/129),4021,(7052/257)]
  weight := ![(154801/77951),(69281778193/125812914),1,0]
  loss := ![(-128/1289),(-1152/1289),(-1024/1289),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(-68906116465/125812914),0,0,0],
    ![0,(23137845515/41937638),0,0],
    ![(129/193),(-64/193),0,0],
    ![0,0,(-1160457/77951),0],
    ![(-67033138867/1132316226),0,(-276560954659/566158113),0],
    ![0,(996592226121/1803318434),(-1160457/77951),0],
    ![0,0,0,0],
    ![0,0,0,(34507568278/62906457)],
    ![(-68906116465/125812914),0,0,(34507568278/62906457)],
    ![0,(257/385),0,(-256/385)],
    ![(2736177256/1312149183),(388104282848843/705936260454),0,(15494/16833)],
    ![0,0,(-1160457/77951),(8874063980240/16166959449)],
    ![(-67033138867/1132316226),0,(-276560954659/566158113),(27158457051656/48500878347)],
    ![0,(257/385),0,(-256/385)],
    ![0,0,0,0]]
  reject T := ([3, 10, 14] : List Nat).contains (supportMask T)

theorem reduced2_valid : reduced2.Valid := by decide +kernel

def reduced2Sink : Sink reduced2 where
  node := ![(3482403/1289),(94503/1289),(943353/1289),0]
  diag := ![52,3133,475,0]
  gap := 1
  L := ![![1,(65/34),(59/102),0],![0,1,(125365/27469933),0],![0,0,1,0],![0,0,0,0]]
  piv := ![102,(27469933/34),(73925313380/82409799),0]
theorem reduced2Sink_valid : reduced2Sink.Valid := by decide +kernel

def reduced2Branch : Branch reduced2 where
  invader := 2
  source := {
    node := ![(266369/5611),(130765/5611),0,(83225/5611)]
    diag := ![(1/2048),(1/32),0,(1/16)]
    gap := (1/4096)
    L := ![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,(32768/65791),0,1]]
    piv := ![(1/2048),(12533377/134739968),0,(65791/2048)] }
theorem reduced2Branch_valid : reduced2Branch.Valid := by decide +kernel

def reduced3Order : Fin 4 → Fin 5 := ![0,3,4,2]
def reduced3 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced3Order i) (reduced3Order j)
  r i := reducedR (reduced3Order i)
  loser := 3
  cap := ![(44265420953/33153),(40465/129),4021,33708]
  weight := ![1,(137420175973/256886196),(252627/154844),0]
  loss := ![(-512/4097),(-270464/528513),(8/4097),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(137414305325/256886196),0,0],
    ![1,(16/129),0,0],
    ![0,0,(-9657389/154844),0],
    ![1,0,(252627/154844),0],
    ![0,(1983846472637/3682035476),(-9657389/154844),0],
    ![0,0,0,0],
    ![0,0,0,(-36305356513/64221549)],
    ![(4080743/38711),0,0,(180333127871/64221549)],
    ![0,(-64/193),0,(129/193)],
    ![1,(-2032/193),0,(4144/193)],
    ![0,0,(-1177793016767/2311975764),(-129199817701/2311975764)],
    ![(-64/20489),0,(1/20489),(-2049/20489)],
    ![0,(177229140949325/331126306644),(-6720385173/199593916),(4624/1289)],
    ![0,0,0,0]]
  reject T := ([1, 3, 10, 11, 13] : List Nat).contains (supportMask T)

theorem reduced3_valid : reduced3.Valid := by decide +kernel

def reduced3Sink : Sink reduced3 where
  node := ![(9657432/176171),(2252/43),(379540/4097),0]
  diag := ![(1/8193),(1/32),(1/8193),0]
  gap := (1/16384)
  L := ![![1,(-131072/8191),0,0],![0,1,(536805376/4415159205377),0],![0,0,1,0],![0,0,0,0]]
  piv := ![(8191/67117056),(4415159205377/549755805696),(36129388974121471/296332487636203610112),0]
theorem reduced3Sink_valid : reduced3Sink.Valid := by decide +kernel

def reduced3Branch : Branch reduced3 where
  invader := 0
  source := {
    node := ![0,(94503/1289),(943353/1289),(3482403/1289)]
    diag := ![0,3133,475,52]
    gap := 1
    L := ![![0,0,0,0],![0,1,(125365/27469933),0],![0,0,1,0],![0,(65/34),(59/102),1]]
    piv := ![0,(27469933/34),(73925313380/82409799),102] }
theorem reduced3Branch_valid : reduced3Branch.Valid := by decide +kernel

def reduced4Order : Fin 4 → Fin 5 := ![0,1,4,3]
def reduced4 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced4Order i) (reduced4Order j)
  r i := reducedR (reduced4Order i)
  loser := 3
  cap := ![(44265420953/33153),(7052/257),4021,(40465/129)]
  weight := ![(28763/664),1,(23451/332),0]
  loss := ![0,(-256/257),0,1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(-117089/42662),0,0],
    ![1,(32/257),0,0],
    ![0,0,(-896965/332),0],
    ![(28763/664),0,(23451/332),0],
    ![0,(1286903/21331),(-896965/332),0],
    ![0,0,0,0],
    ![0,0,0,0],
    ![1,0,0,(16/129)],
    ![0,(-256/385),0,(257/385)],
    ![1,(32/385),0,(16/385)],
    ![0,0,(-896965/332),(1793930/10707)],
    ![(28763/664),0,(23451/332),(128/129)],
    ![0,(-256/385),0,(257/385)],
    ![0,0,0,0]]
  reject T := ([1, 3, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced4_valid : reduced4.Valid := by decide +kernel

def reduced4Sink : Sink reduced4 where
  node := ![(62004136/1052929),(6795/257),(97475186/1052929),0]
  diag := ![(1/1025),(1/16),(1/1025),0]
  gap := (1/2048)
  L := ![![1,(-32768/1023),0,0],![0,1,(6285312/33419132801),0],![0,0,1,0],![0,0,0,0]]
  piv := ![(1023/1049600),(33419132801/1073740800),(6829831179699/7015344357585920),0]
theorem reduced4Sink_valid : reduced4Sink.Valid := by decide +kernel

def reduced4Branch : Branch reduced4 where
  invader := 1
  source := {
    node := ![(9657432/176171),0,(379540/4097),(2252/43)]
    diag := ![(1/8193),0,(1/8193),(1/32)]
    gap := (1/16384)
    L := ![![1,0,0,(-131072/8191)],![0,0,0,0],![0,0,1,0],![0,0,(536805376/4415159205377),1]]
    piv := ![(8191/67117056),0,(36129388974121471/296332487636203610112),(4415159205377/549755805696)] }
theorem reduced4Branch_valid : reduced4Branch.Valid := by decide +kernel

def reduced5Order : Fin 4 → Fin 5 := ![0,1,2,4]
def reduced5 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced5Order i) (reduced5Order j)
  r i := reducedR (reduced5Order i)
  loser := 3
  cap := ![(44265420953/33153),(7052/257),33708,4021]
  weight := ![(257/32),1,(188447/6156),0]
  loss := ![-64,(-2054/257),-2049,1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,0,0,0],
    ![1,(32/257),0,0],
    ![0,0,(-1393645/6156),0],
    ![(257/32),0,(188447/6156),0],
    ![0,0,(-1393645/6156),0],
    ![0,0,0,0],
    ![0,0,0,(-1167940/1539)],
    ![(2392336643/201769056),0,0,(-376894/6305283)],
    ![0,(2335880/131841),0,(-1167940/1539)],
    ![(2392336643/201769056),(2394598007/1620457731),0,(-376894/6305283)],
    ![0,0,(364235/6156),(-2570/9)],
    ![(-64/20489),0,(-2049/20489),(1/20489)],
    ![0,(20/3),(364235/6156),(-2570/9)],
    ![0,0,0,0]]
  reject T := ([1, 3, 13] : List Nat).contains (supportMask T)

theorem reduced5_valid : reduced5.Valid := by decide +kernel

def reduced5Sink : Sink reduced5 where
  node := ![(11149192/257),(6795/257),1539,0]
  diag := ![(1/16385),(1/16),1,0]
  gap := (1/32768)
  L := ![![1,(-524288/16383),(-524288/16383),0],![0,1,(-274877906944/141012097300481),0],![0,0,1,0],![0,0,0,0]]
  piv := ![(16383/268451840),(141012097300481/4398046494720),(4475865529093490687/2310342202171080704),0]
theorem reduced5Sink_valid : reduced5Sink.Valid := by decide +kernel

def reduced5Branch : Branch reduced5 where
  invader := 2
  source := {
    node := ![(62004136/1052929),(6795/257),0,(97475186/1052929)]
    diag := ![(1/1025),(1/16),0,(1/1025)]
    gap := (1/2048)
    L := ![![1,(-32768/1023),0,0],![0,1,0,(6285312/33419132801)],![0,0,0,0],![0,0,0,1]]
    piv := ![(1023/1049600),(33419132801/1073740800),0,(6829831179699/7015344357585920)] }
theorem reduced5Branch_valid : reduced5Branch.Valid := by decide +kernel

def reducedCycle : CertifiedCycle.Packet 5 4 5 where
  A := reducedA
  r := reducedR
  q := ![68,3420,368,100000,74]
  node := ![![(11149192/257),(6795/257),1539,0,0],![0,(83225/5611),(266369/5611),(130765/5611),0],![0,0,(3482403/1289),(94503/1289),(943353/1289)],![(9657432/176171),0,0,(2252/43),(379540/4097)],![(62004136/1052929),(6795/257),0,0,(97475186/1052929)]]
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
  cap := ![(44265420953/33153),(7052/257),33708,(40465/129),4021]
  facetOf := ![1,2,3,4,0]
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

end Maths.LotkaVolterraRelayReduction.Catalogue.Sample10723052
