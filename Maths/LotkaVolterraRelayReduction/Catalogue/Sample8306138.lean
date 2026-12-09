import Maths.LotkaVolterraRelayReduction.CatalogueInput

/-! Source and reduced cycle certificates for the original six-species witness manifest. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue.Sample8306138
open CertifiedFace
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A : Fin 6 → Fin 6 → ℚ := ![![-1,0,0,0,16,0],![0,-1,32,0,0,32],![0,0,-1,32,0,8],![1,0,-32,-1,64,0],![-64,0,0,-64,-1,0],![0,-32,-4,16,0,-1]]
def r : Fin 6 → ℚ := ![-680,-3173,-1457,-946,6062,1570]
def pivot : Fin 6 := 4
def keep : Fin 5 → Fin 6 := ![0,1,2,3,5]
def reducedA := schurA A pivot keep
def reducedR := schurR A r pivot keep

def source1Order : Fin 5 → Fin 6 := ![0,2,4,5,3]
def source1 : CertifiedFace.Input (Fin 5) where
  A i j := A (source1Order i) (source1Order j)
  r i := r (source1Order i)
  loser := 4
  cap := ![96329,77357672,6063,7736227,483416]
  weight := ![(209219540/18429593),(1569/1457),(142287716793/111720192766),1,0]
  loss := ![(-819/205),(-32/33),(16/205),(-256/33),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-20150333906887/111720192766),0,0],
    ![(209219540/18429593),0,(142287716793/111720192766),0,0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,(-11095/1457),0],
    ![1,0,0,0,0],
    ![0,(1569/1457),0,1,0],
    ![1,0,0,0,0],
    ![0,0,(-20150333906887/111720192766),(-11095/1457),0],
    ![(209219540/18429593),0,(142287716793/111720192766),(-11095/1457),0],
    ![0,(1569/1457),(-20150333906887/111720192766),1,0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,(1/1025),0,0,(32/1025)],
    ![1,0,0,0,0],
    ![0,0,(837624789961/1899243277022),0,(885107280/313303081)],
    ![(4097/6145),0,(16/6145),0,(-1024/6145)],
    ![0,(-6442612960019/94377945753),(-410010030315497/12172746960738),0,(216304923376/94377945753)],
    ![(4720665216084/432376681373),(491382113/307644093),(30244111698561829/23589606982348134),0,(22960/211149)],
    ![0,0,0,1,16],
    ![1,0,0,0,0],
    ![0,(1/5153),0,(8/5153),(160/5153)],
    ![1,0,0,0,0],
    ![0,0,(-39370315143767/26924566456606),(-11095/1457),(12415612000/4441531913)],
    ![(4097/6145),0,(16/6145),0,(-1024/6145)],
    ![0,(-16900/140321),(-7168/140321),(5121/140321),(-112/140321)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 16, 17, 18, 19, 21, 24, 25, 26, 27, 29, 30] : List Nat).contains (supportMask T)

theorem source1_valid : source1.Valid := by decide +kernel

def source1Sink : Sink source1 where
  node := ![(96312/1025),(3701/11),(49582/1025),(2466/11),0]
  diag := ![1,1,(1/4),2,0]
  gap := (1/8)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(7/4),(7/4),(1/4),(15/4),0]
theorem source1Sink_valid : source1Sink.Valid := by decide +kernel

def source1Branch : Branch source1 where
  invader := 3
  source := {
    node := ![(49160248/1055745),(12928771/211149),(47941678/1055745),0,(10017902/211149)]
    diag := ![571,142,143,0,143]
    gap := 1
    L := ![![1,0,(4/285),0,(-143/1140)],![0,1,0,0,(16/141)],![0,0,1,0,0],![0,0,0,0,0],![0,0,(107536/14061057),0,1]]
    piv := ![1140,282,(11969900372/42183171),0,(4687019/17860)] }
theorem source1Branch_valid : source1Branch.Valid := by decide +kernel

def source2Order : Fin 5 → Fin 6 := ![0,1,4,5,2]
def source2 : CertifiedFace.Input (Fin 5) where
  A i j := A (source2Order i) (source2Order j)
  r i := r (source2Order i)
  loser := 4
  cap := ![96329,2723001596,6063,7736227,77357672]
  weight := ![(6061/680),1,1,(1587/785),0]
  loss := ![0,(-256/1025),0,(8/1025),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-12037/85),0,0],
    ![(6061/680),0,1,0,0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,(-23533/785),0],
    ![1,0,0,0,0],
    ![0,1,0,(1587/785),0],
    ![1,0,0,0,0],
    ![0,0,(-12037/85),(-23533/785),0],
    ![(6061/680),0,1,(-23533/785),0],
    ![0,1,(-12037/85),(1587/785),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,1,0,0,32],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,1,0,0,32],
    ![0,1,0,0,32],
    ![0,0,0,(-57903/8635),(32/11)],
    ![1,0,0,0,0],
    ![0,(-256/9249),0,(8/9249),(1025/9249)],
    ![1,0,0,0,0],
    ![0,0,(-12037/85),(-57903/8635),(32/11)],
    ![(6061/680),0,1,(-57903/8635),(32/11)],
    ![0,(-256/9249),0,(8/9249),(1025/9249)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 6, 7, 9, 11, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source2_valid : source2.Valid := by decide +kernel

def source2Sink : Sink source2 where
  node := ![(96312/1025),(47067/1025),(49582/1025),(103106/1025),0]
  diag := ![1,1,(1/4),1,0]
  gap := (1/8)
  L := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(7/4),(7/4),(1/4),(7/4),0]
theorem source2Sink_valid : source2Sink.Valid := by decide +kernel

def source2Branch : Branch source2 where
  invader := 1
  source := {
    node := ![(96312/1025),0,(49582/1025),(2466/11),(3701/11)]
    diag := ![1,0,(1/4),2,1]
    gap := (1/8)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(7/4),0,(1/4),(15/4),(7/4)] }
theorem source2Branch_valid : source2Branch.Valid := by decide +kernel

def source3Order : Fin 5 → Fin 6 := ![1,3,4,5,0]
def source3 : CertifiedFace.Input (Fin 5) where
  A i j := A (source3Order i) (source3Order j)
  r i := r (source3Order i)
  loser := 4
  cap := ![2723001596,483416,6063,7736227,96329]
  weight := ![1,(551/86),1,(3173/1570),0]
  loss := ![0,(-1024/4097),(16/4097),0,1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,(-17589/43),0,0],
    ![1,0,0,0,0],
    ![0,(1769912871/276588470),(1591569/3216145),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-47067/1570),0],
    ![1,0,0,(3173/1570),0],
    ![0,1,0,0,0],
    ![(1/1025),(512/1025),0,(32/1025),0],
    ![0,0,(-17589/43),(-47067/1570),0],
    ![1,0,(-17589/43),(3173/1570),0],
    ![0,(2213415/352342),(-28671/4097),(-47067/1570),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,1,0,0,1],
    ![1,0,0,0,0],
    ![0,0,(4407/8815),0,(451269/17630)],
    ![1,0,0,0,0],
    ![0,(-1024/6145),(16/6145),0,(4097/6145)],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,1,0,0,1],
    ![(1/1025),(512/1025),0,(32/1025),(512/1025)],
    ![0,0,(4407/8815),(-47067/1570),(451269/17630)],
    ![1,0,(4407/8815),(3173/1570),(451269/17630)],
    ![0,(-1024/6145),(16/6145),0,(4097/6145)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 5, 7, 10, 11, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 30] : List Nat).contains (supportMask T)

theorem source3_valid : source3.Valid := by decide +kernel

def source3Sink : Sink source3 where
  node := ![(22999339/247025),(22766/241),(3918/241),(25212802/247025),0]
  diag := ![(1/4097),1,1,(1/4097),0]
  gap := (1/8192)
  L := ![![1,0,0,0,0],![0,1,0,(-65536/33558527),0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(4095/16781312),(8191/4096),(8191/4096),(133127200769/563156111847424),0]
theorem source3Sink_valid : source3Sink.Valid := by decide +kernel

def source3Branch : Branch source3 where
  invader := 1
  source := {
    node := ![(47067/1025),0,(49582/1025),(103106/1025),(96312/1025)]
    diag := ![1,0,(1/4),1,1]
    gap := (1/8)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(7/4),0,(1/4),(7/4),(7/4)] }
theorem source3Branch_valid : source3Branch.Valid := by decide +kernel

def source4Order : Fin 5 → Fin 6 := ![1,2,3,4,5]
def source4 : CertifiedFace.Input (Fin 5) where
  A i j := A (source4Order i) (source4Order j)
  r i := r (source4Order i)
  loser := 4
  cap := ![2723001596,77357672,483416,6063,7736227]
  weight := ![(6415343/101536),(4097/32),1,64,0]
  loss := ![-32,(-1404076/1707),(-10960/1707),(-701440/1707),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,32,0,0,0],
    ![0,0,1,0,0],
    ![1,0,0,0,0],
    ![0,(1/1025),(32/1025),0,0],
    ![1,(32/1025),(1024/1025),0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,32,0,0,0],
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,(-774505250171/519965856),(-189042043/16248933),(-12098690752/16248933),0],
    ![0,0,0,0,0],
    ![0,0,0,0,(-38661153/12692)],
    ![(9903670511/104074400),0,0,0,(-4097/4100)],
    ![0,(1048114853/3350688),0,0,(-56925799/104709)],
    ![(-256/9249),(1025/9249),0,0,(8/9249)],
    ![0,0,1,0,0],
    ![(1/1025),0,(512/1025),0,(32/1025)],
    ![0,(1/5153),(160/5153),0,(8/5153)],
    ![(-256/1062945),(205/212589),(10976/354315),0,(8/1062945)],
    ![0,0,0,0,(-38661153/12692)],
    ![(9903670511/104074400),0,0,0,(-4097/4100)],
    ![0,(1048114853/3350688),0,0,(-56925799/104709)],
    ![(-256/9249),(1025/9249),0,0,(8/9249)],
    ![0,0,(-154644612/12999781),(-9897255168/12999781),(-38661153/12692)],
    ![(9903670511/104074400),0,(-4/1025),(-256/1025),(-4097/4100)],
    ![0,(-16900/140321),(-112/140321),(-7168/140321),(5121/140321)],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 19, 20, 21, 22, 23, 27, 30] : List Nat).contains (supportMask T)

theorem source4_valid : source4.Valid := by decide +kernel

def source4Sink : Sink source4 where
  node := ![(189043067/5121),(6415375/5121),(433646/5121),(3290158/5121),0]
  diag := ![(1/16385),1,1,1,0]
  gap := (1/32768)
  L := ![![1,(-524288/16383),0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![(16383/268451840),(8520946647041/4398046494720),(32767/16384),(32767/16384),0]
theorem source4Sink_valid : source4Sink.Valid := by decide +kernel

def source4Branch : Branch source4 where
  invader := 1
  source := {
    node := ![(22999339/247025),0,(22766/241),(3918/241),(25212802/247025)]
    diag := ![(1/4097),0,1,1,(1/4097)]
    gap := (1/8192)
    L := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,1,0,(-65536/33558527)],![0,0,0,1,0],![0,0,0,0,1]]
    piv := ![(4095/16781312),0,(8191/4096),(8191/4096),(133127200769/563156111847424)] }
theorem source4Branch_valid : source4Branch.Valid := by decide +kernel

def source5Order : Fin 5 → Fin 6 := ![0,2,3,4,1]
def source5 : CertifiedFace.Input (Fin 5) where
  A i j := A (source5Order i) (source5Order j)
  r i := r (source5Order i)
  loser := 4
  cap := ![96329,77357672,483416,6063,2723001596]
  weight := ![(17343636229/3022453252),(459777/298685),1,(13396711406233/11451319758515),0]
  loss := ![(-93184/23461),(39328/211149),(209920/211149),(16384/211149),1]
  dual := tableRow #[
    ![0,0,0,0,0],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,1,0,0],
    ![1,0,0,0,0],
    ![0,(1/1025),(32/1025),0,0],
    ![1,0,0,0,0],
    ![0,0,0,(-1770858981340707/11451319758515),0],
    ![(147093527813/15112266260),0,0,(2500589972821/2290263951703),0],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,(155570498229/64227131605),(73584845662317/194672435894755),0],
    ![(4097/6145),0,(-1024/6145),(16/6145),0],
    ![0,(-680613041542807/19347478879365),(8309466650497/3869495775873),(-21469169144589581/1247706563475645),0],
    ![0,0,0,0,0],
    ![0,0,0,0,1],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,1,0,0],
    ![1,0,0,0,0],
    ![0,(1/1025),(32/1025),0,0],
    ![1,0,0,0,0],
    ![0,0,0,0,1],
    ![0,0,0,0,1],
    ![0,1,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,0,1],
    ![(4097/6145),0,(-1024/6145),(16/6145),0],
    ![0,(-680613041542807/19347478879365),(8309466650497/3869495775873),(-21469169144589581/1247706563475645),0],
    ![0,0,0,0,0]]
  reject T := ([1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] : List Nat).contains (supportMask T)

theorem source5_valid : source5.Valid := by decide +kernel

def source5Sink : Sink source5 where
  node := ![(49160248/1055745),(12928771/211149),(10017902/211149),(47941678/1055745),0]
  diag := ![571,142,143,143,0]
  gap := 1
  L := ![![1,0,(-143/1140),(4/285),0],![0,1,(16/141),0,0],![0,0,1,(107536/14061057),0],![0,0,0,1,0],![0,0,0,0,0]]
  piv := ![1140,282,(4687019/17860),(11969900372/42183171),0]
theorem source5Sink_valid : source5Sink.Valid := by decide +kernel

def source5Branch : Branch source5 where
  invader := 0
  source := {
    node := ![0,(6415375/5121),(433646/5121),(3290158/5121),(189043067/5121)]
    diag := ![0,1,1,1,(1/16385)]
    gap := (1/32768)
    L := ![![0,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,(-524288/16383),0,0,1]]
    piv := ![0,(8520946647041/4398046494720),(32767/16384),(32767/16384),(16383/268451840)] }
theorem source5Branch_valid : source5Branch.Valid := by decide +kernel

def sourceCycle : CertifiedCycle.Packet 6 5 5 where
  A := A
  r := r
  q := ![1000,16,134,31,1,9]
  node := ![![(49160248/1055745),0,(12928771/211149),(10017902/211149),(47941678/1055745),0],![(96312/1025),0,(3701/11),0,(49582/1025),(2466/11)],![(96312/1025),(47067/1025),0,0,(49582/1025),(103106/1025)],![0,(22999339/247025),0,(22766/241),(3918/241),(25212802/247025)],![0,(189043067/5121),(6415375/5121),(433646/5121),(3290158/5121),0]]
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
  cap := ![96329,2723001596,77357672,483416,6063,7736227]
  facetOf := ![3,0,2,1,0,4]
theorem sourceGeometry_valid : sourceGeometry.Valid sourceCycle := by decide +kernel
theorem sourceCaps_strict : ∀ i, (sourceGeometry.ambient sourceCycle).capRate i < 0 := by decide +kernel
theorem sourceSeparated : CertifiedCycle.Geometry.Separated sourceCycle := by decide +kernel

def reduced1Order : Fin 4 → Fin 5 := ![0,2,4,3]
def reduced1 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced1Order i) (reduced1Order j)
  r i := reducedR (reduced1Order i)
  loser := 3
  cap := ![(97337/1025),(6359112/241),(746723/241),(23007/241)]
  weight := ![(209219540/18429593),(1569/1457),1,0]
  loss := ![(-819/205),(-32/33),(-256/33),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(209219540/18429593),0,0,0],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,(-11095/1457),0],
    ![(209219540/18429593),0,(-11095/1457),0],
    ![0,(1569/1457),1,0],
    ![0,0,0,0],
    ![0,0,0,(885107280/313303081)],
    ![(4097/6145),0,0,(-1024/6145)],
    ![0,(-6442612960019/94377945753),0,(216304923376/94377945753)],
    ![(4720665216084/432376681373),(491382113/307644093),0,(22960/211149)],
    ![0,0,(-11095/1457),(12415612000/4441531913)],
    ![(4097/6145),0,0,(-1024/6145)],
    ![0,(-16900/140321),(5121/140321),(-112/140321)],
    ![0,0,0,0]]
  reject T := ([2, 3, 9, 13, 14] : List Nat).contains (supportMask T)

theorem reduced1_valid : reduced1.Valid := by decide +kernel

def reduced1Sink : Sink reduced1 where
  node := ![(96312/1025),(3701/11),(2466/11),0]
  diag := ![1,1,2,0]
  gap := (1/2)
  L := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![2049,1,3,0]
theorem reduced1Sink_valid : reduced1Sink.Valid := by decide +kernel

def reduced1Branch : Branch reduced1 where
  invader := 2
  source := {
    node := ![(49160248/1055745),(12928771/211149),0,(10017902/211149)]
    diag := ![571,142,0,143]
    gap := 1
    L := ![![1,0,0,(1170289/1170548)],![0,1,0,(16/141)],![0,0,0,0],![0,0,0,1]]
    piv := ![1170548,282,0,(281622049283/165047268)] }
theorem reduced1Branch_valid : reduced1Branch.Valid := by decide +kernel

def reduced2Order : Fin 4 → Fin 5 := ![0,1,4,2]
def reduced2 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced2Order i) (reduced2Order j)
  r i := reducedR (reduced2Order i)
  loser := 3
  cap := ![(97337/1025),(226622268/241),(746723/241),(6359112/241)]
  weight := ![1,1,(1587/785),0]
  loss := ![0,(-256/1025),(8/1025),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,(-23533/785),0],
    ![1,0,(-23533/785),0],
    ![0,1,(1587/785),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![0,0,0,1],
    ![0,1,0,32],
    ![0,1,0,32],
    ![0,0,(-57903/8635),(32/11)],
    ![1,0,(-57903/8635),(32/11)],
    ![0,(-256/9249),(8/9249),(1025/9249)],
    ![0,0,0,0]]
  reject T := ([2, 3, 8, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced2_valid : reduced2.Valid := by decide +kernel

def reduced2Sink : Sink reduced2 where
  node := ![(96312/1025),(47067/1025),(103106/1025),0]
  diag := ![1,1,1,0]
  gap := (1/2)
  L := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![2049,1,1,0]
theorem reduced2Sink_valid : reduced2Sink.Valid := by decide +kernel

def reduced2Branch : Branch reduced2 where
  invader := 1
  source := {
    node := ![(96312/1025),0,(2466/11),(3701/11)]
    diag := ![1,0,2,1]
    gap := (1/2)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]
    piv := ![2049,0,3,1] }
theorem reduced2Branch_valid : reduced2Branch.Valid := by decide +kernel

def reduced3Order : Fin 4 → Fin 5 := ![1,3,4,0]
def reduced3 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced3Order i) (reduced3Order j)
  r i := reducedR (reduced3Order i)
  loser := 3
  cap := ![(226622268/241),(23007/241),(746723/241),(97337/1025)]
  weight := ![(85379980063/59233944760),1,(55427831/37336240),0]
  loss := ![0,(-1024/4097),0,1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(39439764/39669755),0,0],
    ![1,0,0,0],
    ![0,0,(-5288446216269/118467889520),0],
    ![(85379980063/59233944760),0,(55427831/37336240),0],
    ![0,(24870865236183/30335183960215),(-5288446216269/118467889520),0],
    ![0,0,0,0],
    ![0,0,0,(819/205)],
    ![1,0,0,0],
    ![0,(-1024/6145),0,(4097/6145)],
    ![1,0,0,0],
    ![0,0,(-5288446216269/118467889520),(819/205)],
    ![(85379980063/59233944760),0,(55427831/37336240),(819/205)],
    ![0,(-1024/6145),0,(4097/6145)],
    ![0,0,0,0]]
  reject T := ([1, 3, 9, 10, 11, 14] : List Nat).contains (supportMask T)

theorem reduced3_valid : reduced3.Valid := by decide +kernel

def reduced3Sink : Sink reduced3 where
  node := ![(22999339/247025),(22766/241),(25212802/247025),0]
  diag := ![(1/4097),1,(1/4097),0]
  gap := (1/8192)
  L := ![![1,0,0,0],![0,1,(-65536/137506066431),0],![0,0,1,0],![0,0,0,0]]
  piv := ![(4095/16781312),(33562623/4096),(563083047067649/2307532202671337472),0]
theorem reduced3Sink_valid : reduced3Sink.Valid := by decide +kernel

def reduced3Branch : Branch reduced3 where
  invader := 1
  source := {
    node := ![(47067/1025),0,(103106/1025),(96312/1025)]
    diag := ![1,0,1,1]
    gap := (1/2)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,1]]
    piv := ![1,0,1,2049] }
theorem reduced3Branch_valid : reduced3Branch.Valid := by decide +kernel

def reduced4Order : Fin 4 → Fin 5 := ![1,2,3,4]
def reduced4 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced4Order i) (reduced4Order j)
  r i := reducedR (reduced4Order i)
  loser := 3
  cap := ![(226622268/241),(6359112/241),(23007/241),(746723/241)]
  weight := ![(6415343/101536),(4097/32),1,0]
  loss := ![-32,(-1404076/1707),(-10960/1707),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,1,0,0],
    ![1,32,0,0],
    ![0,0,0,0],
    ![1,0,0,0],
    ![0,(-774505250171/519965856),(-189042043/16248933),0],
    ![0,0,0,0],
    ![0,0,0,(-38661153/12692)],
    ![(9903670511/104074400),0,0,(-4097/4100)],
    ![0,(1048114853/3350688),0,(-56925799/104709)],
    ![(-256/9249),(1025/9249),0,(8/9249)],
    ![0,0,(-154644612/12999781),(-38661153/12692)],
    ![(9903670511/104074400),0,(-4/1025),(-4097/4100)],
    ![0,(-16900/140321),(-112/140321),(5121/140321)],
    ![0,0,0,0]]
  reject T := ([1, 2, 3, 5, 11, 14] : List Nat).contains (supportMask T)

theorem reduced4_valid : reduced4.Valid := by decide +kernel

def reduced4Sink : Sink reduced4 where
  node := ![(189043067/5121),(6415375/5121),(433646/5121),0]
  diag := ![(1/16385),1,1,0]
  gap := (1/32768)
  L := ![![1,(-524288/16383),0,0],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  piv := ![(16383/268451840),(8520946647041/4398046494720),(134250495/16384),0]
theorem reduced4Sink_valid : reduced4Sink.Valid := by decide +kernel

def reduced4Branch : Branch reduced4 where
  invader := 1
  source := {
    node := ![(22999339/247025),0,(22766/241),(25212802/247025)]
    diag := ![(1/4097),0,1,(1/4097)]
    gap := (1/8192)
    L := ![![1,0,0,0],![0,0,0,0],![0,0,1,(-65536/137506066431)],![0,0,0,1]]
    piv := ![(4095/16781312),0,(33562623/4096),(563083047067649/2307532202671337472)] }
theorem reduced4Branch_valid : reduced4Branch.Valid := by decide +kernel

def reduced5Order : Fin 4 → Fin 5 := ![0,2,3,1]
def reduced5 : CertifiedFace.Input (Fin 4) where
  A i j := reducedA (reduced5Order i) (reduced5Order j)
  r i := reducedR (reduced5Order i)
  loser := 3
  cap := ![(97337/1025),(6359112/241),(23007/241),(226622268/241)]
  weight := ![(17343636229/3022453252),(459777/298685),1,0]
  loss := ![(-93184/23461),(39328/211149),(209920/211149),1]
  dual := tableRow #[
    ![0,0,0,0],
    ![(147093527813/15112266260),0,0,0],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,(155570498229/64227131605),0],
    ![(4097/6145),0,(-1024/6145),0],
    ![0,(-680613041542807/19347478879365),(8309466650497/3869495775873),0],
    ![0,0,0,0],
    ![0,0,0,1],
    ![0,0,0,1],
    ![0,1,0,0],
    ![0,1,0,0],
    ![0,0,0,1],
    ![(4097/6145),0,(-1024/6145),0],
    ![0,(-680613041542807/19347478879365),(8309466650497/3869495775873),0],
    ![0,0,0,0]]
  reject T := ([2, 3, 5, 8, 9, 10, 11, 12, 13] : List Nat).contains (supportMask T)

theorem reduced5_valid : reduced5.Valid := by decide +kernel

def reduced5Sink : Sink reduced5 where
  node := ![(49160248/1055745),(12928771/211149),(10017902/211149),0]
  diag := ![571,142,143,0]
  gap := 1
  L := ![![1,0,(1170289/1170548),0],![0,1,(16/141),0],![0,0,1,0],![0,0,0,0]]
  piv := ![1170548,282,(281622049283/165047268),0]
theorem reduced5Sink_valid : reduced5Sink.Valid := by decide +kernel

def reduced5Branch : Branch reduced5 where
  invader := 0
  source := {
    node := ![0,(6415375/5121),(433646/5121),(189043067/5121)]
    diag := ![0,1,1,(1/16385)]
    gap := (1/32768)
    L := ![![0,0,0,0],![0,1,0,0],![0,0,1,0],![0,(-524288/16383),0,1]]
    piv := ![0,(8520946647041/4398046494720),(134250495/16384),(16383/268451840)] }
theorem reduced5Branch_valid : reduced5Branch.Valid := by decide +kernel

def reducedCycle : CertifiedCycle.Packet 5 4 5 where
  A := reducedA
  r := reducedR
  q := ![1000,16,134,31,9]
  node := ![![(49160248/1055745),0,(12928771/211149),(10017902/211149),0],![(96312/1025),0,(3701/11),0,(2466/11)],![(96312/1025),(47067/1025),0,0,(103106/1025)],![0,(22999339/247025),0,(22766/241),(25212802/247025)],![0,(189043067/5121),(6415375/5121),(433646/5121),0]]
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
  cap := ![(97337/1025),(226622268/241),(6359112/241),(23007/241),(746723/241)]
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

end Maths.LotkaVolterraRelayReduction.Catalogue.Sample8306138
