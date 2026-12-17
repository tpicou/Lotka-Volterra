import Maths.SixSpeciesClassification.Hybrid.Progress91
import Maths.SixSpeciesClassification.Hybrid.Portfolio368Keys
import Maths.SixSpeciesClassification.Hybrid.PortfolioFinalKeys
import Maths.SixSpeciesClassification.Hybrid.Extra107
import Maths.SixSpeciesClassification.Hybrid.WallDet48Keys

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress194
open Points (Key PermanentKey)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-- These are zero-based indices into the original signed point table. -/
def indices : List (Fin 2230) := [4, 5, 82, 84, 86, 87, 90, 103, 105, 115, 116, 135, 164, 246, 253, 254, 338, 339, 340, 343, 344, 346, 350, 351, 352, 412, 428, 429, 430, 431, 440, 442, 444, 445, 447, 448, 449, 513, 516, 517, 518, 519, 521, 522, 524, 528, 529, 548, 744, 771, 776, 796, 801, 832, 833, 837, 839, 841, 852, 853, 870, 880, 882, 883, 884, 885, 886, 897, 898, 900, 903, 905, 906, 923, 927, 974, 975, 976, 977, 978, 1046, 1047, 1064, 1110, 1146, 1148, 1257, 1258, 1259, 1363, 1368, 1372, 1373, 1422, 1426, 1476, 1481, 1488, 1490, 1492, 1495, 1501, 1502, 1503, 1514, 1521, 1522, 1523, 1524, 1525, 1526, 1528, 1529, 1535, 1536, 1539, 1541, 1543, 1545, 1625, 1631, 1635, 1637, 1643, 1730, 1741, 1744, 1757, 1762, 1763, 1764, 1765, 1766, 1770, 1771, 1772, 1774, 1776, 1782, 1784, 1785, 1786, 1788, 1789, 1792, 1804, 1807, 1808, 1811, 1813, 1816, 1822, 1825, 1828, 1829, 1833, 1847, 1848, 1850, 1851, 1898, 1905, 1913, 1914, 1917, 1929, 1971, 1978, 2002, 2031, 2065, 2076, 2077, 2090, 2114, 2138, 2140, 2146, 2147, 2148, 2149, 2151, 2159, 2163, 2166, 2167, 2175, 2199, 2217, 2218, 2226, 2227, 2228, 2229]

def pending : List Key :=
  [(0x6ec810820,0xe4800000),
   (0x7ec420820,0xe8020000),
   (0x5eac30810,0x580400010),
   (0x1e9c30c20,0xc0430000),
   (0x5e9c30c20,0x4c0430000),
   (0x5cbc30420,0xa020020),
   (0x5ebc30420,0x2a020020),
   (0x7a3920810,0x321000800),
   (0x7e3920420,0x322000020),
   (0x76e420802,0x6a020000),
   (0x7ee810808,0x26c000800),
   (0x7ef810808,0x26d000800),
   (0x7cb8b0810,0x838a0000),
   (0x7ed420402,0x5c1400000),
   (0x6e7c22420,0x26800020),
   (0x6e7c22420,0x640000400),
   (0x5eac12810,0x580400010),
   (0x1e9c30460,0xc0430000),
   (0x5e9c30460,0x4c0430000),
   (0x6e6cb0810,0x680010010),
   (0x2e5c70c20,0x240010c00),
   (0x6e5c70c20,0x640010c00),
   (0x6c7cb0810,0x5800800),
   (0x5ebcb0420,0x2a020020),
   (0x5ebcb0420,0x540400400),
   (0x363d30c20,0x140d00400),
   (0x346c18420,0x340410400),
   (0x3c6c18420,0x340410400),
   (0x746c18420,0x740410400),
   (0x7c6c18420,0x740410400),
   (0x5eac70810,0x580400010),
   (0x5cbcb0420,0xa020020),
   (0x385c18c10,0x380410010),
   (0x3c5c18c10,0x380410010),
   (0x785c18c10,0x780410010),
   (0x7494b0c10,0x700400410),
   (0x7c5c18c10,0x780410010),
   (0x1ccc09c20,0x14c000800),
   (0x4e6528808,0x480500000),
   (0x6e6528808,0x480500000),
   (0x4e5528a20,0x440500800),
   (0x6e6c03420,0x640000400),
   (0x5ea8f0420,0x540000400),
   (0x5cdc0a810,0x9008800),
   (0x36a5b0420,0x140500400),
   (0x6e7c03420,0x640000400),
   (0x5eb8f0420,0x540000400),
   (0x347c0a420,0x240008400),
   (0x54a918c30,0x440018400),
   (0x1ec158a08,0x18c008008),
   (0x3ec158a08,0x38c008008),
   (0x7cb8a8810,0x838a0000),
   (0x78e868420,0x20a028000),
   (0x3a5c12620,0xc10400),
   (0x3a5c12620,0x384000000),
   (0x7cb898810,0x83880000),
   (0x6c7d22810,0x83822000),
   (0x7c7d22810,0x83822000),
   (0x5ea148810,0x4c8008000),
   (0x7ea148810,0x6c8008000),
   (0x3a5c98810,0x280018010),
   (0x363d11c20,0x140d00400),
   (0x363c78c20,0x240038400),
   (0x5aa158808,0x588008008),
   (0x5e9198220,0x548008200),
   (0x7aa158808,0x788008008),
   (0x7e9198220,0x748008200),
   (0x34a530620,0x340410400),
   (0x74a530620,0x740410400),
   (0x6ea518220,0x6a008000),
   (0x34a530630,0x340410400),
   (0x74a530630,0x740410400),
   (0x1e5d18904,0xd10800),
   (0x5ed190220,0x54c000200),
   (0x7ed190220,0x74c000200),
   (0x4c5528620,0x440500400),
   (0x66a162320,0x268000300),
   (0x4e5528620,0x440500400),
   (0x663d12920,0x440c12000),
   (0x6e3518808,0xa3008000),
   (0x74d8a8a10,0x209028200),
   (0x6eb928408,0x6c2008000),
   (0x665d22920,0x440d00100),
   (0x2ec522328,0x248000300),
   (0x1e9158c20,0x69008800),
   (0x5e9158c20,0x69008800),
   (0x5eb852810,0x29000800),
   (0x6e7c62420,0x26800020),
   (0x6e7c62420,0x640000400),
   (0x5eac52810,0x580400010),
   (0x5eac72810,0x580400010),
   (0x5cbc72810,0x9020800),
   (0x5ebc72810,0x29020800),
   (0x5e8158c20,0x68008800),
   (0x3a5c18a20,0xc10800),
   (0x5eb883420,0x2a000020),
   (0x4cd8d2820,0x84880020),
   (0x5e90d2810,0x580000010),
   (0x6e5c83810,0x680000010),
   (0x5e98d2810,0x580000010),
   (0x6e5ca3810,0x680000010),
   (0x6e7c83810,0x680000010),
   (0x5eb8d2810,0x580000010),
   (0x6e7ca3810,0x680000010),
   (0x3a9570910,0x180500010),
   (0x78b889810,0x83880000),
   (0x7cb84a420,0x43840000),
   (0x36644a420,0x240008400),
   (0x5ce889420,0xa008020),
   (0x64e962420,0x6900020),
   (0x6ce962420,0x6900020),
   (0x366c4a420,0x240008400),
   (0x387c89810,0x280008010),
   (0x2e5c98804,0x280018000),
   (0x3e5c98804,0x280018000),
   (0x5cec89420,0xa008020),
   (0x366c5a420,0x240018400),
   (0x787562810,0x83022000),
   (0x7c7562810,0x83022000),
   (0x5a990a408,0x20900000),
   (0x1e9511a20,0x140500800),
   (0x4e4509620,0x64100000),
   (0x6cc911620,0x44900000),
   (0x3a5c18320,0xc10000),
   (0x3aa16860c,0x382008008),
   (0x3a5c18a24,0xc10800),
   (0x1e5d18844,0xd10800),
   (0x1e3ca3602,0xca0400),
   (0x3a4852210,0x24800000),
   (0x364891c08,0x24800800),
   (0x64d8b0908,0x830800),
   (0x1e94b0108,0x430000),
   (0x54bc22a04,0xc20800),
   (0x64e8b0908,0x830800),
   (0x64e8b0928,0x24e000000),
   (0x3eb512808,0x180500000),
   (0x64c898850,0x810840),
   (0x3a94b0528,0x430400),
   (0x366c58520,0x240018400),
   (0x1cdca8404,0x8028000),
   (0x5cdca8404,0x8028000),
   (0x3a5c52620,0x384000000),
   (0x3691b0308,0x29020200),
   (0x3694b0308,0x430200),
   (0x36a530a0c,0x430000),
   (0x3e94b0508,0x430400),
   (0x569198320,0x548008200),
   (0x769198320,0x748008200),
   (0x562909610,0x20900400),
   (0x2ecc22148,0x28822000),
   (0x563909a10,0x541100000),
   (0x6e5509620,0x65100000),
   (0x363d12160,0x63802000),
   (0x2e5458320,0x240018200),
   (0x363991520,0x140900500),
   (0x5479a8c04,0x920c00),
   (0x369c0a304,0x29800100),
   (0x5894b0318,0x100400310),
   (0x2e6458320,0x240018200),
   (0x4e9998520,0x440018400),
   (0x36cc0a148,0x2c800100),
   (0x3e34e2410,0x182480010),
   (0x4c6c18328,0x40018200),
   (0x6e8198530,0x440018400),
   (0x5ea591104,0x58a000004),
   (0x74dc0a304,0x740400100),
   (0x364c1260c,0x24800000),
   (0x5cb868310,0x9028200),
   (0x6a39a1104,0x2a2000004),
   (0x1c79a8504,0x29a0000),
   (0x3494b0c10,0x300400410),
   (0x1ccc0a810,0x18c000000),
   (0x5ccc0a810,0x18c000000),
   (0x6cc898420,0x40890000),
   (0x2c9530920,0x40430800),
   (0x1e9512808,0x180500000),
   (0x3e9512808,0x180500000),
   (0x3684b0508,0x28020000),
   (0x1ea512808,0x180500000),
   (0x3ea512808,0x180500000),
   (0x366c98804,0x200018000),
   (0x66a189920,0x60100900),
   (0x347c62850,0x3822000),
   (0x1e950a260,0xc800a000),
   (0x3aa470204,0x430000),
   (0x6c7922408,0x6900000),
   (0x3e94b0108,0x430000),
   (0x74790a250,0x20300a000),
   (0x6c7858310,0x205000300),
   (0x1cb468320,0x148000300),
   (0x6c7849310,0x205000300),
   (0x4e51c9520,0x440100500),
   (0x5cb561310,0x109000300),
   (0x7651d2448,0x4000d2000)]

theorem pending_count :
    indices.length = 194 ∧ indices.Nodup ∧ pending.length = 194 ∧ pending.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = pending := by
  decide +kernel

/-- Some portfolio lists also include cohort keys. Only their intersection
with the two outside lists is used in the finite case split below. -/
def carriers : List Key :=
  (((((ExtraWeak11.keys ++
    Extra.adaptiveRows) ++
    (Wall414.keys ++
    Wall1347.keys)) ++
    ((WallExtra16.keys ++
    WallTrio.keys) ++
    (Wall2028.keys ++
    Wall1435.keys))) ++
    (((WallPair.keys ++
    LastThreePoints.keys) ++
    (DriverSeven.keys ++
    EightEleven.keys)) ++
    ((Portfolio91Keys.keys ++
    Portfolio368Keys.keys) ++
    (Portfolio1896Keys.keys ++
    Portfolio1250Keys.keys)))) ++
    ((((Portfolio551Keys.keys ++
    Portfolio554Keys.keys) ++
    (Portfolio1726Keys.keys ++
    Portfolio751Keys.keys)) ++
    ((Portfolio1711Keys.keys ++
    Portfolio1697Keys.keys) ++
    (Portfolio2021Keys.keys ++
    Portfolio1441Keys.keys))) ++
    (((Portfolio1909Keys.keys ++
    Portfolio1832Keys.keys) ++
    (Portfolio890Keys.keys ++
    Portfolio1355Keys.keys)) ++
    ((Portfolio740Keys.keys ++
    Portfolio1745Keys.keys) ++
    (Extra107.keys ++
    WallDet48Keys.keys)))))

private def stripe (k : Key) : Fin 37 := Fin.ofNat 37 (k.1 + 7*k.2)
private def part (xs : List Key) (i : Fin 37) : List Key :=
  xs.filter fun k => stripe k == i

private theorem own {xs : List Key} {k : Key} (h : k ∈ xs) :
    k ∈ part xs (stripe k) :=
  List.mem_filter.mpr ⟨h, beq_self_eq_true _⟩

private theorem forget {xs : List Key} {i : Fin 37} {k : Key}
    (h : k ∈ part xs i) : k ∈ xs :=
  (List.mem_filter.mp h).1

/-- Stripes reduce comparison costs. Every membership checks both masks. -/
private theorem checked_part (i : Fin 37) :
    (∀ k ∈ part (Extra.splitRows ++ Extra.packetRows) i,
      k ∈ part carriers i ∨ k ∈ part pending i) ∧
    (∀ k ∈ part pending i, k ∈ part Extra.splitRows i ∧ k ∉ part carriers i) := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)

theorem pending_split (k : Key) (hk : k ∈ pending) : k ∈ Extra.splitRows :=
  forget ((checked_part (stripe k)).2 k (own hk)).1

theorem pending_iff (k : Key) :
    k ∈ pending ↔ k ∈ Extra.splitRows ++ Extra.packetRows ∧ k ∉ carriers := by
  constructor
  · intro hk
    exact ⟨List.mem_append.mpr (.inl (pending_split k hk)),
      fun h => ((checked_part (stripe k)).2 k (own hk)).2 (own h)⟩
  · rintro ⟨hk,absent⟩
    rcases (checked_part (stripe k)).1 k (own hk) with found | rest
    · exact False.elim (absent (forget found))
    · exact forget rest

/-- Separate the finite routing check from the dynamical certificates. -/
theorem required_iff_of_resolved
    (known : Extra.Resolves carriers)
    (cohort : ∀ k ∈ Points.cohortRemainder, PermanentKey k) :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [Extra.required_iff_split_and_forest]
  constructor
  · exact fun h k hk => h.1 k (pending_split k hk)
  · intro rest
    have both : Extra.Resolves (Extra.splitRows ++ Extra.packetRows) := by
      intro k hk
      by_cases used : k ∈ carriers
      · exact known k used
      · exact rest k ((pending_iff k).mpr ⟨hk,used⟩)
    refine ⟨fun k hk => both k (List.mem_append.mpr (.inl hk)),cohort,?_⟩
    intro k hk
    rw [← Extra.packet_complete] at hk
    exact both k (List.mem_append.mpr (.inr (List.mem_toFinset.mp hk)))

open Lean Elab Command in
run_cmd do
  for decl in #[``pending_count, ``representatives, ``pending_split, ``pending_iff, ``required_iff_of_resolved] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress194
