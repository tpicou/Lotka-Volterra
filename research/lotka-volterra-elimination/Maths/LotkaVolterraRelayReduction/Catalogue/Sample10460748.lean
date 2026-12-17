import Maths.LotkaVolterraRelayReduction.CatalogueInput

/-! Source and reduced cycle certificates for the original six-species witness manifest. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue.Sample10460748
open CertifiedFace
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A : Fin 6 → Fin 6 → ℚ := ![![-1,0,0,0,0,4],![0,-1,64,0,32,0],![0,0,-1,8,2,0],![1,0,-64,-1,0,32],![0,-16,-1,0,-1,0],![-32,0,0,-32,1,-1]]
def r : Fin 6 → ℚ := ![-77,-1749,-176,-298,736,1137]
def pivot : Fin 6 := 5
def keep : Fin 5 → Fin 6 := ![0,1,2,3,4]
def reducedA := schurA A pivot keep
def reducedR := schurR A r pivot keep

def source1Order : Fin 5 → Fin 6 := ![0,2,4,5,3]
def source1 : CertifiedFace.Input (Fin 5) where
  A i j := A (source1Order i) (source1Order j)
  r i := r (source1Order i)
  loser := 4
  cap := ![7424,538315,737,1875,67127]
  weight := ![(13261605/398563),(735/176),1,(30943745/13732307),0]
  loss := ![(-341/43),(-2764/129),(-5492/129),(12/43),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-11607852189/1208443016),0,0],
    ![1,0,0,0,0],
    ![0,(35725836055/7250658096),(10253176/41196921),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-19764211985/151055377),0],
    ![(13261605/398563),0,0,(30943745/13732307),0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(-447814111/3188504),(-19764211985/151055377),0],
    ![(13261605/398563),0,(-647/88),(30943745/13732307),0],
    ![0,(309545495/6377008),(-17283577/398563),(-19764211985/151055377),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,(1/513),0,0,(8/513)],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,(1/515),(2/515),0,(8/515)],
    ![1,0,0,0,0],
    ![0,0,0,(163213855/151055377),(3286185/797126)],
    ![(1025/1281),0,0,(4/1281),(-128/1281)],
    ![0,(-1690756418425/9801461296),0,(-9751820228113/232172114449),(1700673944/612591331)],
    ![(296542921151/8944949409),(16570757/3949968),0,(231929590169/102731388667),(344/22443)],
    ![0,0,(-27182431/3188504),(163213855/151055377),(3286185/797126)],
    ![(1025/1281),0,(4/1281),(4/1281),(-128/1281)],
    ![0,(-77858687375/1166992464),(-1051771741/6630639),(-430751455015/27643133991),(262706080/72937029)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29] : List Nat).contains (supportMask T)

theorem source1_valid : source1.Valid := by decide +kernel

def source1Sink : Sink source1 where
  node := ![(5687/129),432,304,(3905/129),0]
  diag := ![(1/2),1,2,(1/16),0]
  gap := (1/32)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,(-1/63),0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(15/16),(31/16),(63/16),(31/504),0]
theorem source1Sink_valid : source1Sink.Valid := by decide +kernel

def source1Branch : Branch source1 where
  invader := 2
  source := {
    node := ![(811127/67329),(141544/22443),0,(1498865/67329),(511439/22443)]
    diag := ![444,448,0,54,55]
    gap := 1
    L := ![![1,0,0,(-24/443),(-55/886)],![0,1,0,0,(-32/447)],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,(-13853424/39605833),1]]
    piv := ![886,894,0,(3610636858/39605833),(39605833/396042)] }
theorem source1Branch_valid : source1Branch.Valid := by decide +kernel

def source2Order : Fin 5 → Fin 6 := ![0,1,4,5,2]
def source2 : CertifiedFace.Input (Fin 5) where
  A i j := A (source2Order i) (source2Order j)
  r i := r (source2Order i)
  loser := 4
  cap := ![7424,34473996,737,1875,538315]
  weight := ![(1137/77),1,(875/368),1,0]
  loss := ![0,(-32/513),(2/513),0,1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-11269/368),0,0],
    ![1,0,0,0,0],
    ![0,(529/513),(448507/188784),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-4471/77),0],
    ![(1137/77),0,0,1,0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(-2513041/28336),(-4471/77),0],
    ![(1137/77),0,(-10901/368),1,0],
    ![0,(37423/13167),(10963237/4845456),(-4471/77),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,1,0,0,64],
    ![1,0,0,0,0],
    ![0,0,(-56623/1104),0,(-31/3)],
    ![1,0,0,0,0],
    ![0,(-32/2563),(2/2563),0,(513/2563)],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,1,0,0,64],
    ![0,1,0,0,64],
    ![0,0,(-6005299/85008),(-4471/77),(2084/231)],
    ![(1137/77),0,(-56255/1104),1,(-32/3)],
    ![0,(-32/2563),(2/2563),0,(513/2563)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source2_valid : source2.Valid := by decide +kernel

def source2Sink : Sink source2 where
  node := ![(2408503/66177),(21803/513),(28720/513),(1876033/66177),0]
  diag := ![(1/2),1,2,(1/16),0]
  gap := (1/32)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,(-1/63),0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(15/16),(31/16),(63/16),(31/504),0]
theorem source2Sink_valid : source2Sink.Valid := by decide +kernel

def source2Branch : Branch source2 where
  invader := 1
  source := {
    node := ![(5687/129),0,304,(3905/129),432]
    diag := ![(1/2),0,2,(1/16),1]
    gap := (1/32)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,(-1/63),0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(15/16),0,(63/16),(31/504),(31/16)] }
theorem source2Branch_valid : source2Branch.Valid := by decide +kernel

def source3Order : Fin 5 → Fin 6 := ![1,3,4,5,0]
def source3 : CertifiedFace.Input (Fin 5) where
  A i j := A (source3Order i) (source3Order j)
  r i := r (source3Order i)
  loser := 4
  cap := ![34473996,67127,737,1875,7424]
  weight := ![1,(305744/76437),(40259/16416),1,0]
  loss := ![(-64/525825),(-128/1025),(4/525825),(4/1025),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-501469/16416),0,0],
    ![(529/513),0,(13409/5472),0,0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,(-9707371/76437),0],
    ![1,0,0,0,0],
    ![0,(305744/76437),0,1,0],
    ![1,0,0,0,0],
    ![0,0,(-385354753/2445984),(-9707371/76437),0],
    ![(195753109/39212181),0,(2764195327/1254789792),(-9707371/76437),0],
    ![0,(305744/76437),(-485053/16416),1,0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,1,0,0,1],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,1,0,0,1],
    ![0,1,0,0,1],
    ![0,0,0,(-127379/1095597),(104258704/3286791)],
    ![1,0,0,0,0],
    ![0,(-128/1281),0,(4/1281),(1025/1281)],
    ![1,0,0,0,0],
    ![0,0,(-3225140267/105177312),(-127379/1095597),(104258704/3286791)],
    ![(581608877/562041261),0,(44068504391/17985320352),(-127379/1095597),(104258704/3286791)],
    ![0,(-128/1281),(4/1281),(4/1281),(1025/1281)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source3_valid : source3.Valid := by decide +kernel

def source3Sink : Sink source3 where
  node := ![(21803/513),(19431158/525825),(28720/513),(5503969/525825),0]
  diag := ![1,(1/9),2,(1/9),0]
  gap := (1/16)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,(-8/279),0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(15/8),(7/72),(31/8),(1889/20088),0]
theorem source3Sink_valid : source3Sink.Valid := by decide +kernel

def source3Branch : Branch source3 where
  invader := 1
  source := {
    node := ![(21803/513),0,(28720/513),(1876033/66177),(2408503/66177)]
    diag := ![1,0,2,(1/16),(1/2)]
    gap := (1/32)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,(-1/63),0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(31/16),0,(63/16),(31/504),(15/16)] }
theorem source3Branch_valid : source3Branch.Valid := by decide +kernel

def source4Order : Fin 5 → Fin 6 := ![1,2,3,5,4]
def source4 : CertifiedFace.Input (Fin 5) where
  A i j := A (source4Order i) (source4Order j)
  r i := r (source4Order i)
  loser := 4
  cap := ![34473996,538315,67127,1875,737]
  weight := ![(13535/1749),(1025/8),1,32,0]
  loss := ![-16,(-1050625/1537),(-8200/1537),(-262400/1537),1]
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
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-4347749675/21505704),(-4241707/2688213),(-135734624/2688213),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-3749077/6996)],
    ![(5003281/299079),0,0,0,(-1153/2052)],
    ![0,(3256447/41976),0,0,(-1997696/5247)],
    ![(-32/2563),(513/2563),0,0,(2/2563)],
    ![0,0,1,0,0],
    ![0,0,1,0,0],
    ![0,(1/515),(8/515),0,(2/515)],
    ![(-32/265219),(513/265219),(4104/265219),0,(2/265219)],
    ![0,0,0,0,(-3749077/6996)],
    ![(5003281/299079),0,0,0,(-1153/2052)],
    ![0,(3256447/41976),0,0,(-1997696/5247)],
    ![(-32/2563),(513/2563),0,0,(2/2563)],
    ![0,0,0,0,(-3749077/6996)],
    ![(5003281/299079),0,0,0,(-1153/2052)],
    ![0,(3337858175/53771256),(3256447/6721407),(104206304/6721407),(-242114080/611037)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 19, 20, 21, 22, 23, 27] : List Nat).contains (supportMask T)

theorem source4_valid : source4.Valid := by decide +kernel

def source4Sink : Sink source4 where
  node := ![(4242219/1537),(108288/1537),(47350/1537),(232369/1537),0]
  diag := ![(1/65537),1,(1/8),(1/8),0]
  gap := (1/131072)
  L := ![![1,(-4194304/65535),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(65535/4295032832),(545353472278529/281474976645120),(16383/65536),(16383/65536),0]
theorem source4Sink_valid : source4Sink.Valid := by decide +kernel

def source4Branch : Branch source4 where
  invader := 1
  source := {
    node := ![(21803/513),0,(19431158/525825),(5503969/525825),(28720/513)]
    diag := ![1,0,(1/9),(1/9),2]
    gap := (1/16)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,(-8/279),1]]
    piv := ![(15/8),0,(7/72),(1889/20088),(31/8)] }
theorem source4Branch_valid : source4Branch.Valid := by decide +kernel

def source5Order : Fin 5 → Fin 6 := ![0,2,3,5,1]
def source5 : CertifiedFace.Input (Fin 5) where
  A i j := A (source5Order i) (source5Order j)
  r i := r (source5Order i)
  loser := 4
  cap := ![7424,538315,67127,1875,34473996]
  weight := ![(182548967/17138209),(6761/1892),1,(2723575702/1771467603),0]
  loss := ![(-174592/22443),(27328/22443),(22016/22443),(2048/7481),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,1,0,0],
    ![1,0,0,0,0],
    ![0,(1/513),(8/513),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-1423829965450/19486143633),0],
    ![(318458950/17138209),0,0,(2229212650/1771467603),0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(39456575/17138209),(11758059350/19486143633),0],
    ![(1025/1281),0,(-128/1281),(4/1281),0],
    ![0,(-5605243642575/105365708932),(49707695009/26341427233),(-379861881689194/29950202763921),0],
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
    ![(1025/1281),0,(-128/1281),(4/1281),0],
    ![0,(-5605243642575/105365708932),(49707695009/26341427233),(-379861881689194/29950202763921),0],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] : List Nat).contains (supportMask T)

theorem source5_valid : source5.Valid := by decide +kernel

def source5Sink : Sink source5 where
  node := ![(811127/67329),(141544/22443),(511439/22443),(1498865/67329),0]
  diag := ![444,448,55,54,0]
  gap := 1
  L := ![![1,0,(-55/886),(-24/443),0],![0,1,(-32/447),0,0],![0,0,1,(-13853424/39605833),0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![886,894,(39605833/396042),(3610636858/39605833),0]
theorem source5Sink_valid : source5Sink.Valid := by decide +kernel

def source5Branch : Branch source5 where
  invader := 0
  source := {
    node := ![0,(108288/1537),(47350/1537),(232369/1537),(4242219/1537)]
    diag := ![0,1,(1/8),(1/8),(1/65537)]
    gap := (1/131072)
    L := ![![0,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,(-4194304/65535),0,0,1]]
    piv := ![0,(545353472278529/281474976645120),(16383/65536),(16383/65536),(65535/4295032832)] }
theorem source5Branch_valid : source5Branch.Valid := by decide +kernel

def sourceCycle : CertifiedCycle.Packet 6 5 5 where
  A := A
  r := r
  q := ![10000,77,1223,104,138,1]
  node := ![![(811127/67329),0,(141544/22443),(511439/22443),0,(1498865/67329)],![(5687/129),0,432,0,304,(3905/129)],![(2408503/66177),(21803/513),0,0,(28720/513),(1876033/66177)],![0,(21803/513),0,(19431158/525825),(28720/513),(5503969/525825)],![0,(4242219/1537),(108288/1537),(47350/1537),0,(232369/1537)]]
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
  cap := ![7424,34473996,538315,67127,737,1875]
  facetOf := ![3,0,2,1,4,0]
theorem sourceGeometry_valid : sourceGeometry.Valid sourceCycle := by decide +kernel
theorem sourceCaps_strict : ∀ i, (sourceGeometry.ambient sourceCycle).capRate i < 0 := by decide +kernel
theorem sourceSeparated : CertifiedCycle.Geometry.Separated sourceCycle := by decide +kernel

def reduced1Order : Fin 4 → Fin 5 := ![0,2,4,3]
def reduced1 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced1Order i) (reduced1Order j)
  r i := reducedR (reduced1Order i)
  loser := 3
  cap := ![(7420/129),(1808843/1025),737,(59671/1025)]
  weight := ![(13261605/398563),(735/176),1,0]
  loss := ![(-341/43),(-2764/129),(-5492/129),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(13261605/398563),0,0,0],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,(-447814111/3188504),0],
    ![(13261605/398563),0,(-647/88),0],
    ![0,(309545495/6377008),(-17283577/398563),0],
    ![0,0,0,0],
    ![0,0,0,(3286185/797126)],
    ![(1025/1281),0,0,(-128/1281)],
    ![0,(-1690756418425/9801461296),0,(1700673944/612591331)],
    ![(296542921151/8944949409),(16570757/3949968),0,(344/22443)],
    ![0,0,(-27182431/3188504),(3286185/797126)],
    ![(1025/1281),0,(4/1281),(-128/1281)],
    ![0,(-77858687375/1166992464),(-1051771741/6630639),(262706080/72937029)],
    ![0,0,0,0]]
  reject T := ([2, 3, 9, 13] : List Nat).contains (supportMask T)

theorem reduced1_valid : reduced1.Valid := by decide +kernel

def reduced1Sink : Sink reduced1 where
  node := ![(5687/129),432,304,0]
  diag := ![(1/2),1,2,0]
  gap := (1/2)
  L := ![![1,0,(-1/64),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![128,1,(95/32),0]
theorem reduced1Sink_valid : reduced1Sink.Valid := by decide +kernel

def reduced1Branch : Branch reduced1 where
  invader := 2
  source := {
    node := ![(811127/67329),(141544/22443),0,(511439/22443)]
    diag := ![444,448,0,55]
    gap := 1
    L := ![![1,0,0,(113097/114550)],![0,1,0,(-32/447)],![0,0,0,0],![0,0,0,1]]
    piv := ![114550,894,0,(55350741577/51203850)] }
theorem reduced1Branch_valid : reduced1Branch.Valid := by decide +kernel

def reduced2Order : Fin 4 → Fin 5 := ![0,1,4,2]
def reduced2 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced2Order i) (reduced2Order j)
  r i := reducedR (reduced2Order i)
  loser := 3
  cap := ![(7420/129),(138147852/1025),737,(1808843/1025)]
  weight := ![1,1,(875/368),0]
  loss := ![0,(-32/513),(2/513),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,(-12373/368),0],
    ![1,0,(-10901/368),0],
    ![0,(577/513),(447403/188784),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![0,0,0,1],
    ![0,1,0,64],
    ![0,1,0,64],
    ![0,0,(-57727/1104),(-28/3)],
    ![1,0,(-56255/1104),(-32/3)],
    ![0,(-32/2563),(2/2563),(513/2563)],
    ![0,0,0,0]]
  reject T := ([2, 3, 8, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced2_valid : reduced2.Valid := by decide +kernel

def reduced2Sink : Sink reduced2 where
  node := ![(2408503/66177),(21803/513),(28720/513),0]
  diag := ![(1/2),1,2,0]
  gap := (1/2)
  L := ![![1,0,(-1/64),0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![128,1,(95/32),0]
theorem reduced2Sink_valid : reduced2Sink.Valid := by decide +kernel

def reduced2Branch : Branch reduced2 where
  invader := 1
  source := {
    node := ![(5687/129),0,304,432]
    diag := ![(1/2),0,2,1]
    gap := (1/2)
    L := ![![1,0,(-1/64),0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]
    piv := ![128,0,(95/32),1] }
theorem reduced2Branch_valid : reduced2Branch.Valid := by decide +kernel

def reduced3Order : Fin 4 → Fin 5 := ![1,3,4,0]
def reduced3 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced3Order i) (reduced3Order j)
  r i := reducedR (reduced3Order i)
  loser := 3
  cap := ![(138147852/1025),(59671/1025),737,(7420/129)]
  weight := ![1,1,(875/368),0]
  loss := ![(-64/525825),(-128/1025),(4/525825),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,1,0,0],
    ![1,0,0,0],
    ![0,0,(-22677/368),0],
    ![(1025/513),0,(437099/188784),0],
    ![0,1,(-10901/368),0],
    ![0,0,0,0],
    ![0,0,0,(341/43)],
    ![1,0,0,0],
    ![0,(-128/1281),0,(1025/1281)],
    ![1,0,0,0],
    ![0,0,(-473159/15824),(341/43)],
    ![(7417/7353),0,(6432403/2705904),(341/43)],
    ![0,(-128/1281),(4/1281),(1025/1281)],
    ![0,0,0,0]]
  reject T := ([1, 3, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced3_valid : reduced3.Valid := by decide +kernel

def reduced3Sink : Sink reduced3 where
  node := ![(21803/513),(19431158/525825),(28720/513),0]
  diag := ![1,(1/9),2,0]
  gap := (1/2)
  L := ![![1,0,0,0],![0,1,(-32/2041),0],![0,0,1,0],![0,0,0,0]]
  piv := ![1,(2041/9),(54083/18369),0]
theorem reduced3Sink_valid : reduced3Sink.Valid := by decide +kernel

def reduced3Branch : Branch reduced3 where
  invader := 1
  source := {
    node := ![(21803/513),0,(28720/513),(2408503/66177)]
    diag := ![1,0,2,(1/2)]
    gap := (1/2)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,(-1/64),1]]
    piv := ![1,0,(95/32),128] }
theorem reduced3Branch_valid : reduced3Branch.Valid := by decide +kernel

def reduced4Order : Fin 4 → Fin 5 := ![1,2,3,4]
def reduced4 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced4Order i) (reduced4Order j)
  r i := reducedR (reduced4Order i)
  loser := 3
  cap := ![(138147852/1025),(1808843/1025),(59671/1025),737]
  weight := ![(13535/1749),(1025/8),1,0]
  loss := ![-16,(-1050625/1537),(-8200/1537),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,1,0,0],
    ![1,64,0,0],
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(-4347749675/21505704),(-4241707/2688213),0],
    ![0,0,0,0],
    ![0,0,0,(-3749077/6996)],
    ![(5003281/299079),0,0,(-1153/2052)],
    ![0,(3256447/41976),0,(-1997696/5247)],
    ![(-32/2563),(513/2563),0,(2/2563)],
    ![0,0,0,(-3749077/6996)],
    ![(5003281/299079),0,0,(-1153/2052)],
    ![0,(3337858175/53771256),(3256447/6721407),(-242114080/611037)],
    ![0,0,0,0]]
  reject T := ([1, 2, 3, 5, 11] : List Nat).contains (supportMask T)

theorem reduced4_valid : reduced4.Valid := by decide +kernel

def reduced4Sink : Sink reduced4 where
  node := ![(4242219/1537),(108288/1537),(47350/1537),0]
  diag := ![(1/65537),1,(1/8),0]
  gap := (1/131072)
  L := ![![1,(-4194304/65535),0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(65535/4295032832),(545353472278529/281474976645120),(16793599/65536),0]
theorem reduced4Sink_valid : reduced4Sink.Valid := by decide +kernel

def reduced4Branch : Branch reduced4 where
  invader := 1
  source := {
    node := ![(21803/513),0,(19431158/525825),(28720/513)]
    diag := ![1,0,(1/9),2]
    gap := (1/2)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,(-32/2041)],![0,0,0,1]]
    piv := ![1,0,(2041/9),(54083/18369)] }
theorem reduced4Branch_valid : reduced4Branch.Valid := by decide +kernel

def reduced5Order : Fin 4 → Fin 5 := ![0,2,3,1]
def reduced5 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced5Order i) (reduced5Order j)
  r i := reducedR (reduced5Order i)
  loser := 3
  cap := ![(7420/129),(1808843/1025),(59671/1025),(138147852/1025)]
  weight := ![(182548967/17138209),(6761/1892),1,0]
  loss := ![(-174592/22443),(27328/22443),(22016/22443),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(318458950/17138209),0,0,0],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,(39456575/17138209),0],
    ![(1025/1281),0,(-128/1281),0],
    ![0,(-5605243642575/105365708932),(49707695009/26341427233),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![0,0,0,1],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,0,1],
    ![(1025/1281),0,(-128/1281),0],
    ![0,(-5605243642575/105365708932),(49707695009/26341427233),0],
    ![0,0,0,0]]
  reject T := ([2, 3, 5, 8, 9, 10, 11, 12, 13] : List Nat).contains (supportMask T)

theorem reduced5_valid : reduced5.Valid := by decide +kernel

def reduced5Sink : Sink reduced5 where
  node := ![(811127/67329),(141544/22443),(511439/22443),0]
  diag := ![444,448,55,0]
  gap := 1
  L := ![![1,0,(113097/114550),0],![0,1,(-32/447),0],![0,0,1,0],![0,0,0,0]]
  piv := ![114550,894,(55350741577/51203850),0]
theorem reduced5Sink_valid : reduced5Sink.Valid := by decide +kernel

def reduced5Branch : Branch reduced5 where
  invader := 0
  source := {
    node := ![0,(108288/1537),(47350/1537),(4242219/1537)]
    diag := ![0,1,(1/8),(1/65537)]
    gap := (1/131072)
    L := ![![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,(-4194304/65535),0,1]]
    piv := ![0,(545353472278529/281474976645120),(16793599/65536),(65535/4295032832)] }
theorem reduced5Branch_valid : reduced5Branch.Valid := by decide +kernel

def reducedCycle : CertifiedCycle.Packet 5 4 5 where
  A := reducedA
  r := reducedR
  q := ![10000,77,1223,104,138]
  node := ![![(811127/67329),0,(141544/22443),(511439/22443),0],![(5687/129),0,432,0,304],![(2408503/66177),(21803/513),0,0,(28720/513)],![0,(21803/513),0,(19431158/525825),(28720/513)],![0,(4242219/1537),(108288/1537),(47350/1537),0]]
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
  cap := ![(7420/129),(138147852/1025),(1808843/1025),(59671/1025),737]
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

end Maths.LotkaVolterraRelayReduction.Catalogue.Sample10460748
