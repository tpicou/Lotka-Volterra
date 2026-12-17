import Maths.SixSpeciesClassification.Hybrid.YieldSlimLink
import Maths.SixSpeciesClassification.Hybrid.FinalPack01
import Maths.SixSpeciesClassification.Hybrid.FinalPack02
import Maths.SixSpeciesClassification.Hybrid.FinalPack03
import Maths.SixSpeciesClassification.Hybrid.FinalPack04
import Maths.SixSpeciesClassification.Hybrid.FinalPack05
import Maths.SixSpeciesClassification.Hybrid.FinalPack06
import Maths.SixSpeciesClassification.Hybrid.FinalPack07
import Maths.SixSpeciesClassification.Hybrid.FinalPack08
import Maths.SixSpeciesClassification.Hybrid.FinalPack09
import Maths.SixSpeciesClassification.Hybrid.FinalPack10
import Maths.SixSpeciesClassification.Hybrid.FinalPack11
import Maths.SixSpeciesClassification.Hybrid.FinalPack12
import Maths.SixSpeciesClassification.Hybrid.FinalPack13
import Maths.SixSpeciesClassification.Hybrid.FinalPack14
import Maths.SixSpeciesClassification.Hybrid.FinalPack15
import Maths.SixSpeciesClassification.Hybrid.FinalPack16
import Maths.SixSpeciesClassification.Hybrid.FinalPack17
import Maths.SixSpeciesClassification.Hybrid.FinalPack18
import Maths.SixSpeciesClassification.Hybrid.FinalPack19
import Maths.SixSpeciesClassification.Hybrid.FinalPack20
import Maths.SixSpeciesClassification.Hybrid.FinalPack21
import Maths.SixSpeciesClassification.Hybrid.FinalPack22
import Maths.SixSpeciesClassification.Hybrid.FinalPack23
import Maths.SixSpeciesClassification.Hybrid.FinalPack24
import Maths.SixSpeciesClassification.Hybrid.FinalPack25
import Maths.SixSpeciesClassification.Hybrid.FinalPack26
import Maths.SixSpeciesClassification.Hybrid.FinalPack27
import Maths.SixSpeciesClassification.Hybrid.FinalPack28
import Maths.SixSpeciesClassification.Hybrid.FinalPack29
import Maths.SixSpeciesClassification.Hybrid.FinalPack30
import Maths.SixSpeciesClassification.Hybrid.FinalPack31
import Maths.SixSpeciesClassification.Hybrid.FinalPack32
import Maths.SixSpeciesClassification.Hybrid.FinalPack33
import Maths.SixSpeciesClassification.Hybrid.FinalPack34
import Maths.SixSpeciesClassification.Hybrid.FinalPack35
import Maths.SixSpeciesClassification.Hybrid.FinalPack36
import Maths.SixSpeciesClassification.Hybrid.FinalPack37
import Maths.SixSpeciesClassification.Hybrid.FinalPack38
import Maths.SixSpeciesClassification.Hybrid.FinalPack39
import Maths.SixSpeciesClassification.Hybrid.FinalPack40
import Maths.SixSpeciesClassification.Hybrid.FinalPack41
import Maths.SixSpeciesClassification.Hybrid.FinalPack42
import Maths.SixSpeciesClassification.Hybrid.FinalPack43
import Maths.SixSpeciesClassification.Hybrid.FinalPack44
import Maths.SixSpeciesClassification.Hybrid.FinalPack45
import Maths.SixSpeciesClassification.Hybrid.FinalPack46
import Maths.SixSpeciesClassification.Hybrid.FinalPack47
import Maths.SixSpeciesClassification.Hybrid.FinalPack48
import Maths.SixSpeciesClassification.Hybrid.FinalPack49
import Maths.SixSpeciesClassification.Hybrid.FinalPack50
import Maths.SixSpeciesClassification.Hybrid.FinalPack51
import Maths.SixSpeciesClassification.Hybrid.FinalPack52
import Maths.SixSpeciesClassification.Hybrid.FinalPack53
import Maths.SixSpeciesClassification.Hybrid.FinalPack54
import Maths.SixSpeciesClassification.Hybrid.FinalPack55
import Maths.SixSpeciesClassification.Hybrid.FinalPack56
import Maths.SixSpeciesClassification.Hybrid.FinalPack57
import Maths.SixSpeciesClassification.Hybrid.FinalPack58
import Maths.SixSpeciesClassification.Hybrid.FinalPack59
import Maths.SixSpeciesClassification.Hybrid.FinalPack60
import Maths.SixSpeciesClassification.Hybrid.FinalPack61
import Maths.SixSpeciesClassification.Hybrid.FinalPack62
import Maths.SixSpeciesClassification.Hybrid.FinalPack63
import Maths.SixSpeciesClassification.Hybrid.FinalPack64
import Maths.SixSpeciesClassification.Hybrid.FinalPack65

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.FinalTemplates
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/- Each index refers to the ordered table. Template names use the source IDs. -/
def indices01 : List (Fin 551) := [78, 81, 85, 87, 90, 91, 92, 94, 98, 99, 102, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125]

theorem block01 : Assembly.Checked indices01 :=
  Assembly.add (j := 78) Template78.cycles Template78.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 81) Template65.cycles Template65.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 85) Template643.cycles Template643.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 87) Template539.cycles Template539.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 90) Template691.cycles Template691.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 91) Template744.cycles Template744.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 92) Template72.cycles Template72.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 94) Template81.cycles Template81.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 98) Template88.cycles Template88.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 99) Template83.cycles Template83.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 102) Template571.cycles Template571.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 103) Template105.cycles Template105.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 104) Template513.cycles Template513.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 106) Template497.cycles Template497.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 109) Template95.cycles Template95.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 110) Template100.cycles Template100.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 111) Template21.cycles Template21.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 112) Template596.cycles Template596.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 113) Template48.cycles Template48.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 114) Template93.cycles Template93.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 115) Template747.cycles Template747.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 116) Template134.cycles Template134.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 117) Template572.cycles Template572.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 119) Template490.cycles Template490.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 120) Template133.cycles Template133.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 121) Template488.cycles Template488.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 122) Template706.cycles Template706.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 123) Template117.cycles Template117.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 124) Template715.cycles Template715.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 125) Template107.cycles Template107.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices02 : List (Fin 551) := [126, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 160, 161]

theorem block02 : Assembly.Checked indices02 :=
  Assembly.add (j := 126) Template16.cycles Template16.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 129) Template541.cycles Template541.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 130) Template106.cycles Template106.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 132) Template108.cycles Template108.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 133) Template663.cycles Template663.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 134) Template149.cycles Template149.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 135) Template486.cycles Template486.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 136) Template123.cycles Template123.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 137) Template22.cycles Template22.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 138) Template96.cycles Template96.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 139) Template141.cycles Template141.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 140) Template150.cycles Template150.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 141) Template520.cycles Template520.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 143) Template525.cycles Template525.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 144) Template662.cycles Template662.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 145) Template102.cycles Template102.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 146) Template118.cycles Template118.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 147) Template484.cycles Template484.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 148) Template595.cycles Template595.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 149) Template518.cycles Template518.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 150) Template632.cycles Template632.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 151) Template112.cycles Template112.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 152) Template578.cycles Template578.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 153) Template113.cycles Template113.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 154) Template103.cycles Template103.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 155) Template496.cycles Template496.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 156) Template94.cycles Template94.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 157) Template720.cycles Template720.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 160) Template537.cycles Template537.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 161) Template721.cycles Template721.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices03 : List (Fin 551) := [162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 186, 187, 188, 189, 190, 191, 192, 193]

theorem block03 : Assembly.Checked indices03 :=
  Assembly.add (j := 162) Template20.cycles Template20.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 163) Template130.cycles Template130.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 164) Template124.cycles Template124.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 165) Template146.cycles Template146.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 166) Template236.cycles Template236.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 167) Template182.cycles Template182.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 168) Template162.cycles Template162.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 169) Template726.cycles Template726.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 170) Template144.cycles Template144.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 171) Template735.cycles Template735.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 172) Template575.cycles Template575.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 173) Template677.cycles Template677.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 174) Template115.cycles Template115.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 175) Template492.cycles Template492.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 176) Template555.cycles Template555.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 177) Template743.cycles Template743.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 178) Template507.cycles Template507.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 179) Template152.cycles Template152.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 180) Template638.cycles Template638.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 181) Template155.cycles Template155.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 182) Template487.cycles Template487.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 183) Template712.cycles Template712.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 186) Template154.cycles Template154.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 187) Template10.cycles Template10.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 188) Template17.cycles Template17.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 189) Template730.cycles Template730.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 190) Template119.cycles Template119.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 191) Template128.cycles Template128.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 192) Template177.cycles Template177.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 193) Template216.cycles Template216.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices04 : List (Fin 551) := [194, 195, 196, 197, 199, 200, 201, 202, 203, 205, 206, 208, 210, 211, 212, 214, 215, 219, 220, 221, 222, 223, 226, 228, 229, 230, 231, 232, 233, 234]

theorem block04 : Assembly.Checked indices04 :=
  Assembly.add (j := 194) Template530.cycles Template530.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 195) Template104.cycles Template104.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 196) Template524.cycles Template524.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 197) Template153.cycles Template153.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 199) Template142.cycles Template142.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 200) Template760.cycles Template760.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 201) Template99.cycles Template99.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 202) Template198.cycles Template198.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 203) Template213.cycles Template213.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 205) Template734.cycles Template734.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 206) Template205.cycles Template205.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 208) Template489.cycles Template489.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 210) Template651.cycles Template651.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 211) Template47.cycles Template47.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 212) Template573.cycles Template573.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 214) Template40.cycles Template40.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 215) Template137.cycles Template137.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 219) Template746.cycles Template746.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 220) Template245.cycles Template245.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 221) Template160.cycles Template160.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 222) Template188.cycles Template188.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 223) Template679.cycles Template679.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 226) Template563.cycles Template563.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 228) Template151.cycles Template151.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 229) Template211.cycles Template211.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 230) Template523.cycles Template523.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 231) Template166.cycles Template166.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 232) Template197.cycles Template197.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 233) Template190.cycles Template190.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 234) Template208.cycles Template208.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices05 : List (Fin 551) := [235, 236, 238, 239, 240, 241, 243, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267]

theorem block05 : Assembly.Checked indices05 :=
  Assembly.add (j := 235) Template234.cycles Template234.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 236) Template251.cycles Template251.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 238) Template121.cycles Template121.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 239) Template147.cycles Template147.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 240) Template705.cycles Template705.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 241) Template718.cycles Template718.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 243) Template672.cycles Template672.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 245) Template196.cycles Template196.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 246) Template157.cycles Template157.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 247) Template179.cycles Template179.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 248) Template239.cycles Template239.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 249) Template260.cycles Template260.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 250) Template569.cycles Template569.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 251) Template574.cycles Template574.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 252) Template680.cycles Template680.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 253) Template223.cycles Template223.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 254) Template163.cycles Template163.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 255) Template217.cycles Template217.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 256) Template508.cycles Template508.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 257) Template127.cycles Template127.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 258) Template138.cycles Template138.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 259) Template18.cycles Template18.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 260) Template156.cycles Template156.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 261) Template199.cycles Template199.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 262) Template164.cycles Template164.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 263) Template235.cycles Template235.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 264) Template517.cycles Template517.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 265) Template528.cycles Template528.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 266) Template222.cycles Template222.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 267) Template577.cycles Template577.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices06 : List (Fin 551) := [268, 269, 270, 272, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299]

theorem block06 : Assembly.Checked indices06 :=
  Assembly.add (j := 268) Template189.cycles Template189.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 269) Template243.cycles Template243.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 270) Template289.cycles Template289.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 272) Template765.cycles Template765.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 274) Template257.cycles Template257.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 275) Template741.cycles Template741.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 276) Template320.cycles Template320.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 277) Template242.cycles Template242.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 278) Template247.cycles Template247.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 279) Template284.cycles Template284.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 280) Template286.cycles Template286.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 281) Template762.cycles Template762.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 282) Template27.cycles Template27.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 283) Template173.cycles Template173.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 284) Template377.cycles Template377.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 285) Template594.cycles Template594.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 286) Template671.cycles Template671.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 287) Template176.cycles Template176.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 288) Template184.cycles Template184.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 289) Template210.cycles Template210.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 290) Template212.cycles Template212.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 291) Template187.cycles Template187.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 292) Template255.cycles Template255.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 293) Template742.cycles Template742.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 294) Template175.cycles Template175.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 295) Template252.cycles Template252.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 296) Template232.cycles Template232.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 297) Template159.cycles Template159.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 298) Template509.cycles Template509.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 299) Template675.cycles Template675.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices07 : List (Fin 551) := [300, 301, 302, 303, 304, 306, 307, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332]

theorem block07 : Assembly.Checked indices07 :=
  Assembly.add (j := 300) Template719.cycles Template719.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 301) Template226.cycles Template226.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 302) Template302.cycles Template302.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 303) Template607.cycles Template607.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 304) Template612.cycles Template612.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 306) Template143.cycles Template143.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 307) Template148.cycles Template148.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 309) Template219.cycles Template219.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 310) Template388.cycles Template388.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 311) Template394.cycles Template394.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 312) Template250.cycles Template250.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 313) Template294.cycles Template294.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 314) Template521.cycles Template521.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 315) Template557.cycles Template557.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 316) Template731.cycles Template731.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 317) Template215.cycles Template215.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 318) Template376.cycles Template376.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 319) Template515.cycles Template515.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 320) Template499.cycles Template499.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 321) Template231.cycles Template231.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 323) Template317.cycles Template317.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 324) Template338.cycles Template338.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 325) Template751.cycles Template751.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 326) Template766.cycles Template766.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 327) Template165.cycles Template165.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 328) Template168.cycles Template168.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 329) Template178.cycles Template178.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 330) Template272.cycles Template272.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 331) Template227.cycles Template227.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 332) Template237.cycles Template237.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices08 : List (Fin 551) := [333, 334, 335, 336, 337, 339, 340, 341, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364]

theorem block08 : Assembly.Checked indices08 :=
  Assembly.add (j := 333) Template259.cycles Template259.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 334) Template341.cycles Template341.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 335) Template522.cycles Template522.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 336) Template548.cycles Template548.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 337) Template636.cycles Template636.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 339) Template678.cycles Template678.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 340) Template221.cycles Template221.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 341) Template195.cycles Template195.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 343) Template362.cycles Template362.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 344) Template745.cycles Template745.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 345) Template767.cycles Template767.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 346) Template238.cycles Template238.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 347) Template248.cycles Template248.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 348) Template285.cycles Template285.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 349) Template311.cycles Template311.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 350) Template337.cycles Template337.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 351) Template562.cycles Template562.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 352) Template622.cycles Template622.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 353) Template713.cycles Template713.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 354) Template33.cycles Template33.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 355) Template174.cycles Template174.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 356) Template288.cycles Template288.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 357) Template390.cycles Template390.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 358) Template610.cycles Template610.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 359) Template392.cycles Template392.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 360) Template161.cycles Template161.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 361) Template201.cycles Template201.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 362) Template246.cycles Template246.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 363) Template279.cycles Template279.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 364) Template293.cycles Template293.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices09 : List (Fin 551) := [365, 366, 367, 368, 369, 370, 371, 372, 373, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 387, 388, 389, 390, 391, 392, 393, 395, 396, 398]

theorem block09 : Assembly.Checked indices09 :=
  Assembly.add (j := 365) Template366.cycles Template366.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 366) Template600.cycles Template600.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 367) Template642.cycles Template642.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 368) Template752.cycles Template752.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 369) Template194.cycles Template194.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 370) Template283.cycles Template283.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 371) Template305.cycles Template305.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 372) Template402.cycles Template402.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 373) Template502.cycles Template502.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 375) Template653.cycles Template653.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 376) Template36.cycles Template36.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 377) Template181.cycles Template181.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 378) Template209.cycles Template209.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 379) Template214.cycles Template214.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 380) Template271.cycles Template271.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 381) Template282.cycles Template282.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 382) Template367.cycles Template367.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 383) Template529.cycles Template529.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 384) Template561.cycles Template561.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 385) Template652.cycles Template652.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 387) Template19.cycles Template19.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 388) Template193.cycles Template193.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 389) Template203.cycles Template203.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 390) Template344.cycles Template344.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 391) Template609.cycles Template609.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 392) Template749.cycles Template749.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 393) Template204.cycles Template204.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 395) Template253.cycles Template253.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 396) Template349.cycles Template349.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 398) Template674.cycles Template674.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices10 : List (Fin 551) := [399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428]

theorem block10 : Assembly.Checked indices10 :=
  Assembly.add (j := 399) Template322.cycles Template322.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 400) Template347.cycles Template347.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 401) Template359.cycles Template359.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 402) Template608.cycles Template608.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 403) Template233.cycles Template233.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 404) Template256.cycles Template256.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 405) Template266.cycles Template266.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 406) Template274.cycles Template274.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 407) Template291.cycles Template291.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 408) Template306.cycles Template306.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 409) Template313.cycles Template313.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 410) Template326.cycles Template326.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 411) Template385.cycles Template385.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 412) Template393.cycles Template393.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 413) Template400.cycles Template400.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 414) Template498.cycles Template498.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 415) Template570.cycles Template570.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 416) Template702.cycles Template702.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 417) Template206.cycles Template206.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 418) Template230.cycles Template230.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 419) Template300.cycles Template300.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 420) Template312.cycles Template312.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 421) Template514.cycles Template514.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 422) Template763.cycles Template763.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 423) Template308.cycles Template308.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 424) Template335.cycles Template335.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 425) Template342.cycles Template342.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 426) Template372.cycles Template372.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 427) Template375.cycles Template375.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 428) Template380.cycles Template380.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices11 : List (Fin 551) := [429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459]

theorem block11 : Assembly.Checked indices11 :=
  Assembly.add (j := 429) Template383.cycles Template383.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 430) Template401.cycles Template401.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 431) Template500.cycles Template500.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 432) Template576.cycles Template576.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 433) Template637.cycles Template637.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 434) Template324.cycles Template324.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 435) Template39.cycles Template39.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 436) Template167.cycles Template167.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 437) Template180.cycles Template180.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 438) Template191.cycles Template191.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 439) Template207.cycles Template207.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 440) Template241.cycles Template241.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 441) Template254.cycles Template254.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 442) Template262.cycles Template262.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 443) Template275.cycles Template275.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 444) Template290.cycles Template290.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 445) Template314.cycles Template314.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 446) Template328.cycles Template328.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 447) Template333.cycles Template333.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 448) Template352.cycles Template352.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 450) Template616.cycles Template616.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 451) Template753.cycles Template753.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 452) Template505.cycles Template505.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 453) Template512.cycles Template512.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 454) Template519.cycles Template519.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 455) Template200.cycles Template200.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 456) Template224.cycles Template224.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 457) Template269.cycles Template269.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 458) Template277.cycles Template277.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 459) Template303.cycles Template303.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices12 : List (Fin 551) := [460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489]

theorem block12 : Assembly.Checked indices12 :=
  Assembly.add (j := 460) Template318.cycles Template318.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 461) Template330.cycles Template330.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 462) Template332.cycles Template332.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 463) Template348.cycles Template348.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 464) Template365.cycles Template365.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 465) Template373.cycles Template373.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 466) Template397.cycles Template397.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 467) Template534.cycles Template534.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 468) Template556.cycles Template556.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 469) Template758.cycles Template758.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 470) Template299.cycles Template299.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 471) Template304.cycles Template304.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 472) Template346.cycles Template346.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 473) Template368.cycles Template368.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 474) Template369.cycles Template369.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 475) Template371.cycles Template371.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 476) Template374.cycles Template374.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 477) Template382.cycles Template382.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 478) Template395.cycles Template395.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 479) Template510.cycles Template510.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 480) Template613.cycles Template613.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 481) Template761.cycles Template761.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 482) Template764.cycles Template764.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 483) Template26.cycles Template26.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 484) Template263.cycles Template263.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 485) Template268.cycles Template268.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 486) Template281.cycles Template281.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 487) Template292.cycles Template292.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 488) Template295.cycles Template295.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 489) Template297.cycles Template297.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices13 : List (Fin 551) := [490, 491, 492, 493, 494, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520]

theorem block13 : Assembly.Checked indices13 :=
  Assembly.add (j := 490) Template307.cycles Template307.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 491) Template309.cycles Template309.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 492) Template319.cycles Template319.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 493) Template321.cycles Template321.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 494) Template323.cycles Template323.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 496) Template336.cycles Template336.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 497) Template345.cycles Template345.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 498) Template350.cycles Template350.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 499) Template351.cycles Template351.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 500) Template354.cycles Template354.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 501) Template363.cycles Template363.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 502) Template379.cycles Template379.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 503) Template398.cycles Template398.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 504) Template527.cycles Template527.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 505) Template533.cycles Template533.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 506) Template553.cycles Template553.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 507) Template664.cycles Template664.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 508) Template265.cycles Template265.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 509) Template270.cycles Template270.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 510) Template278.cycles Template278.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 511) Template301.cycles Template301.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 512) Template339.cycles Template339.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 513) Template340.cycles Template340.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 514) Template364.cycles Template364.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 515) Template370.cycles Template370.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 516) Template564.cycles Template564.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 517) Template565.cycles Template565.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 518) Template599.cycles Template599.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 519) Template748.cycles Template748.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 520) Template750.cycles Template750.weak_refuted (by decide +kernel) <|
  Assembly.empty

def indices14 : List (Fin 551) := [521, 522, 523, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 548, 549, 550]

theorem block14 : Assembly.Checked indices14 :=
  Assembly.add (j := 521) Template267.cycles Template267.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 522) Template273.cycles Template273.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 523) Template280.cycles Template280.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 525) Template298.cycles Template298.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 526) Template327.cycles Template327.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 527) Template329.cycles Template329.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 528) Template334.cycles Template334.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 529) Template343.cycles Template343.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 530) Template353.cycles Template353.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 531) Template357.cycles Template357.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 532) Template378.cycles Template378.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 533) Template386.cycles Template386.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 534) Template387.cycles Template387.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 535) Template399.cycles Template399.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 536) Template403.cycles Template403.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 537) Template481.cycles Template481.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 538) Template516.cycles Template516.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 539) Template611.cycles Template611.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 540) Template623.cycles Template623.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 541) Template641.cycles Template641.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 542) Template694.cycles Template694.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 543) Template759.cycles Template759.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 544) Template276.cycles Template276.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 545) Template310.cycles Template310.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 546) Template316.cycles Template316.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 548) Template358.cycles Template358.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 549) Template391.cycles Template391.weak_refuted (by decide +kernel) <|
  Assembly.add (j := 550) Template598.cycles Template598.weak_refuted (by decide +kernel) <|
  Assembly.empty

/-- The blocks reproduce the complete ordered remainder, including multiplicities. -/
theorem exact_list : YieldSlimLink.otherLeft =
    (((indices01 ++ (indices02 ++ indices03)) ++ ((indices04 ++ indices05) ++ (indices06 ++ indices07))) ++ ((indices08 ++ (indices09 ++ indices10)) ++ ((indices11 ++ indices12) ++ (indices13 ++ indices14)))) := by
  decide +kernel

theorem proved : Assembly.Checked YieldSlimLink.otherLeft := by
  rw [exact_list]
  exact (Assembly.join (Assembly.join (Assembly.join block01 (Assembly.join block02 block03)) (Assembly.join (Assembly.join block04 block05) (Assembly.join block06 block07))) (Assembly.join (Assembly.join block08 (Assembly.join block09 block10)) (Assembly.join (Assembly.join block11 block12) (Assembly.join block13 block14))))

/-- Every signed subpattern of each of the final 418 templates, up to relabeling. -/
theorem end_to_end (j : Fin 551) (hj : j ∈ YieldSlimLink.otherLeft)
    {a n : ℕ} (sub : Optional.Subpattern a n (Templates.template j).1 (Templates.template j).2)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  Optional.permanent_of_relabel sub (proved j hj).1 (proved j hj).2 B σ signs

theorem valid_at (u : ℕ) (hu : u < 1819) (mem : Templates.indexAt u ∈ YieldSlimLink.otherLeft) :
    ValidRow (row rows (u+946)) :=
  Templates.valid_at u (Templates.checked_all u hu) (proved _ mem)

open Lean Elab Command in
run_cmd do
  for decl in #[``block01, ``block02, ``block03, ``block04, ``block05, ``block06, ``block07, ``block08, ``block09, ``block10, ``block11, ``block12, ``block13, ``block14, ``exact_list, ``proved, ``end_to_end, ``valid_at] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.FinalTemplates
