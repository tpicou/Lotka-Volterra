import Maths.SixSpeciesClassification.Hybrid.AdaptiveSplit

/-! A direct permanence reduction for point 2028. The template premise
quantifies over every signed subpattern, including deletions that break
strong connectivity. No graph-exclusion certificate is assumed. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio2028
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Points (Key PermanentKey)
open Extra (Resolves portfolioRows)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arcs : Nat := 0x7e51e2104
def negatives : Nat := 0x540140100

theorem point_2028 : Points.representative 2028 = (arcs,negatives) := by
  decide +kernel

/-- The open mathematical hypothesis. An equilibrium, global forward
existence and uniform eventual bounds have their usual quantifiers in
the shared definition of qualitative permanence. -/
def TemplatePermanent : Prop :=
  ∀ a n : Nat, Optional.Subpattern a n arcs negatives →
    ∀ B : Interaction, Realizes a n B → Maths.LotkaVolterra.QualitativelyPermanent B

/-- The stored inverse takes template labels back to the original ones.
Transport uses only the permanent aligned realization and relabeling. -/
theorem permanent_of_assignment (proved : TemplatePermanent) (r : OptionalPilot.Row)
    (ok : WeakInventory.checked arcs negatives r = true) : PermanentKey r.key := by
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true,
    decide_eq_true_eq, Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,aligned⟩,sub⟩ := ok
  let q : Equiv.Perm (Fin 6) := ⟨r.back,r.forward,right,left⟩
  intro B signs
  refine (HKS.common_relabel_iff q B).mp
    (proved r.alignedArcs r.alignedNeg sub (relabel q B) ?_)
  intro i j
  rw [aligned i j]
  exact signs (r.back i) (r.back j)

/-- Only matches in the 124-key portfolio are retained. -/
def tagged : List (Fin 2230 × OptionalPilot.Row) :=
  [(981,⟨(0x6a4150810,0x480050000),0x7200e2104,0x500040100,![0, 4, 1, 3, 2, 5],![0, 2, 4, 3, 1, 5]⟩),
   (982,⟨(0x6e4190420,0x4c0090000),0x7600e2104,0x540040100,![4, 0, 1, 3, 2, 5],![1, 2, 4, 3, 0, 5]⟩),
   (983,⟨(0x7a4150810,0x480050000),0x7a00e2104,0x500040100,![0, 4, 1, 3, 2, 5],![0, 2, 4, 3, 1, 5]⟩),
   (984,⟨(0x7e4190420,0x4c0090000),0x7e00e2104,0x540040100,![4, 0, 1, 3, 2, 5],![1, 2, 4, 3, 0, 5]⟩),
   (1030,⟨(0x68d908808,0x289008000),0x7201e2104,0x500140100,![0, 4, 1, 2, 3, 5],![0, 2, 3, 4, 1, 5]⟩),
   (1031,⟨(0x6ce908220,0x2ca008000),0x7601e2104,0x540140100,![4, 0, 1, 2, 3, 5],![1, 2, 3, 4, 0, 5]⟩),
   (1032,⟨(0x78d908808,0x289008000),0x7a01e2104,0x500140100,![0, 4, 1, 2, 3, 5],![0, 2, 3, 4, 1, 5]⟩),
   (1033,⟨(0x7ce908220,0x2ca008000),0x7e01e2104,0x540140100,![4, 0, 1, 2, 3, 5],![1, 2, 3, 4, 0, 5]⟩),
   (1158,⟨(0x722c03410,0x600001400),0x7240e2104,0x500040100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩),
   (1159,⟨(0x762c03410,0x640001400),0x7640e2104,0x540040100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩),
   (1160,⟨(0x7a2c03410,0x600001400),0x7a40e2104,0x500040100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩),
   (1161,⟨(0x7e2c03410,0x640001400),0x7e40e2104,0x540040100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩),
   (1196,⟨(0x70b8a8208,0x309000200),0x7241e2104,0x500140100,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩),
   (1197,⟨(0x74b8a8208,0x349000200),0x7641e2104,0x540140100,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩),
   (1198,⟨(0x78b8a8208,0x309000200),0x7a41e2104,0x500140100,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩),
   (1199,⟨(0x7cb8a8208,0x349000200),0x7e41e2104,0x540140100,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩),
   (1400,⟨(0x662910404,0x600000404),0x721062104,0x500040100,![3, 1, 0, 4, 2, 5],![2, 1, 4, 0, 3, 5]⟩),
   (1401,⟨(0x764890402,0x600010002),0x7a1062104,0x500040100,![3, 0, 1, 4, 2, 5],![1, 2, 4, 0, 3, 5]⟩),
   (1402,⟨(0x762910404,0x700000404),0x761062104,0x540040100,![3, 1, 0, 4, 2, 5],![2, 1, 4, 0, 3, 5]⟩),
   (1403,⟨(0x7e2910404,0x700000404),0x7e1062104,0x540040100,![3, 1, 0, 4, 2, 5],![2, 1, 4, 0, 3, 5]⟩),
   (1855,⟨(0x722843410,0x600001400),0x7210e2104,0x500040100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩),
   (1856,⟨(0x7a1883410,0x680002010),0x7610e2104,0x540040100,![1, 0, 3, 4, 2, 5],![1, 0, 4, 2, 3, 5]⟩),
   (1857,⟨(0x7a2843410,0x600001400),0x7a10e2104,0x500040100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩),
   (1858,⟨(0x7e2843410,0x640001400),0x7e10e2104,0x540040100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩),
   (1861,⟨(0x721892410,0x600012010),0x721162104,0x500140100,![1, 0, 3, 4, 2, 5],![1, 0, 4, 2, 3, 5]⟩),
   (1862,⟨(0x7a2851410,0x600011400),0x7a1162104,0x500140100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩),
   (1863,⟨(0x7a1892410,0x680012010),0x761162104,0x540140100,![1, 0, 3, 4, 2, 5],![1, 0, 4, 2, 3, 5]⟩),
   (1864,⟨(0x7e1892410,0x680012010),0x7e1162104,0x540140100,![1, 0, 3, 4, 2, 5],![1, 0, 4, 2, 3, 5]⟩),
   (1870,⟨(0x66c888204,0x600000204),0x725062104,0x500040100,![3, 1, 0, 2, 4, 5],![2, 1, 3, 0, 4, 5]⟩),
   (1871,⟨(0x76a908202,0x600008002),0x7a5062104,0x500040100,![3, 0, 1, 2, 4, 5],![1, 2, 3, 0, 4, 5]⟩),
   (1872,⟨(0x76c888204,0x700000204),0x765062104,0x540040100,![3, 1, 0, 2, 4, 5],![2, 1, 3, 0, 4, 5]⟩),
   (1873,⟨(0x7ec888204,0x700000204),0x7e5062104,0x540040100,![3, 1, 0, 2, 4, 5],![2, 1, 3, 0, 4, 5]⟩),
   (1889,⟨(0x70b8a1208,0x309000200),0x7211e2104,0x500140100,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩),
   (1890,⟨(0x78b862208,0x38a000008),0x7611e2104,0x540140100,![1, 0, 4, 2, 3, 5],![1, 0, 3, 4, 2, 5]⟩),
   (1891,⟨(0x78b8a1208,0x309000200),0x7a11e2104,0x500140100,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩),
   (1892,⟨(0x7cb8a1208,0x349000200),0x7e11e2104,0x540140100,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩),
   (1998,⟨(0x729883208,0x600001200),0x7250e2104,0x500040100,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩),
   (1999,⟨(0x7aa843208,0x680002008),0x7650e2104,0x540040100,![1, 0, 3, 2, 4, 5],![1, 0, 3, 2, 4, 5]⟩),
   (2000,⟨(0x7a9883208,0x600001200),0x7a50e2104,0x500040100,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩),
   (2001,⟨(0x7e9883208,0x640001200),0x7e50e2104,0x540040100,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩),
   (2009,⟨(0x72a84a208,0x60000a008),0x725162104,0x500140100,![1, 0, 3, 2, 4, 5],![1, 0, 3, 2, 4, 5]⟩),
   (2010,⟨(0x7a9889208,0x600009200),0x7a5162104,0x500140100,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩),
   (2011,⟨(0x7aa84a208,0x68000a008),0x765162104,0x540140100,![1, 0, 3, 2, 4, 5],![1, 0, 3, 2, 4, 5]⟩),
   (2012,⟨(0x7ea84a208,0x68000a008),0x7e5162104,0x540140100,![1, 0, 3, 2, 4, 5],![1, 0, 3, 2, 4, 5]⟩),
   (2025,⟨(0x7251e2104,0x500140100),0x7251e2104,0x500140100,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩),
   (2026,⟨(0x7a61e1104,0x580180004),0x7651e2104,0x540140100,![1, 0, 2, 3, 4, 5],![1, 0, 2, 3, 4, 5]⟩),
   (2027,⟨(0x7a51e2104,0x500140100),0x7a51e2104,0x500140100,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩),
   (2028,⟨(0x7e51e2104,0x540140100),0x7e51e2104,0x540140100,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩)]

def rows : List OptionalPilot.Row := tagged.map Prod.snd
def keys : List Key := rows.map OptionalPilot.Row.key

def remaining : List Key :=
  [(0x6ec410820,0x68010800), (0x6ec410820,0x648010800), (0x4ecc10820,0x64c00800),
   (0x4ecc10820,0x444400800), (0x5ecc10820,0x64c00800), (0x5ecc10820,0x544400800),
   (0x76e420420,0x12c000420), (0x5eec10820,0xa6c00020), (0x766c10420,0x64800400),
   (0x766c10420,0x544c00400), (0x56ac30420,0x62c20000), (0x5eac30420,0x4c2430000),
   (0x6a5810808,0x224000808), (0x56a920420,0x122900020), (0x6a4850810,0x480850000),
   (0x762910420,0x540900400), (0x5a8c21810,0x480421000), (0x5e8c22420,0x4c0422000),
   (0x726860410,0x500840400), (0x7a58a0410,0x580880010), (0x5aac21810,0x480421000),
   (0x5ec410808,0x488010008), (0x6ec410808,0x688010008), (0x7ec410808,0x688010008),
   (0x56a520420,0x122500020), (0x56a520420,0x502400020), (0x766910420,0x544900400),
   (0x722870410,0x500840400), (0x7a18b0410,0x580880010), (0x56ad20420,0x122d00020),
   (0x6e6510420,0x444500400), (0x766510420,0x544500400), (0x7e6510420,0x544500400),
   (0x766d10420,0x544d00400), (0x5aa160420,0x22060000), (0x6e6150810,0x4c0050000),
   (0x7a6150810,0x480050000), (0x7e6150810,0x4c0050000), (0x6a6950810,0x480850000),
   (0x662918420,0x440900400), (0x662918c20,0x440900400), (0x5a14a8210,0x500000210),
   (0x4e4470a08,0x480010008), (0x4e91a8810,0x21100800), (0x6a3918810,0x480900010),
   (0x76a508408,0x64a008000), (0x7a94a8210,0x709000200), (0x6ec498208,0x64c000200),
   (0x5a9520804,0x128000804), (0x4ec4a2820,0xa8022020), (0x6a5908808,0x2a1008000),
   (0x6e6908220,0x2e2008000), (0x6a9908808,0x2a9008000), (0x76c888220,0x36c000200),
   (0x6a9928808,0x2a9008000), (0x6ea928220,0x2ea008000), (0x6ee908220,0x2ea008000),
   (0x662198420,0x440100400), (0x666898220,0x264000200), (0x66c898220,0x26c000200),
   (0x64e898220,0x24c000200), (0x7238a8208,0x321000200), (0x7638a8208,0x361000200),
   (0x7298a8208,0x329000200), (0x7aa868208,0x3aa000008), (0x76b8a8208,0x369000200),
   (0x7a18a2410,0x580880010), (0x568c22402,0x500400002), (0x5e8c22402,0x580400002),
   (0x6e6910404,0x604000404), (0x766910404,0x704000404), (0x7e6910404,0x704000404),
   (0x763892410,0x602012010), (0x7a3892410,0x682012010), (0x7e3892410,0x682012010),
   (0x66a928202,0x600008002)]

theorem point_bindings :
    tagged.all (fun t => decide (Points.representative t.1 = t.2.key)) = true := by
  decide +kernel

theorem aligned : rows.all (WeakInventory.checked arcs negatives) = true := by
  decide +kernel

theorem assignments_resolve (proved : TemplatePermanent) : Resolves keys := by
  intro k hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  exact permanent_of_assignment proved r (List.all_eq_true.mp aligned r hr)

/-- Check full support and negative masks. These two inclusions certify
the entire partition independently of the generator. -/
theorem checked_partition :
    keys.length = 48 ∧ remaining.length = 76 ∧ (keys ++ remaining).Nodup ∧
    (∀ k ∈ keys ++ remaining, k ∈ portfolioRows) ∧
    (∀ k ∈ portfolioRows, k ∈ keys ++ remaining) := by
  decide +kernel

theorem partition :
    portfolioRows.toFinset = keys.toFinset ∪ remaining.toFinset ∧
    Disjoint keys.toFinset remaining.toFinset ∧
    keys.toFinset.card = 48 ∧ remaining.toFinset.card = 76 := by
  obtain ⟨na,nb,separate⟩ := List.nodup_append.mp checked_partition.2.2.1
  refine ⟨?_, Finset.disjoint_left.mpr ?_, ?_, ?_⟩
  · apply Finset.ext
    intro k
    simp only [Finset.mem_union, List.mem_toFinset, ← List.mem_append]
    exact ⟨checked_partition.2.2.2.2 k,checked_partition.2.2.2.1 k⟩
  · intro k ha hb
    exact separate k (List.mem_toFinset.mp ha) k (List.mem_toFinset.mp hb) rfl
  · exact (List.toFinset_card_of_nodup na).trans checked_partition.1
  · exact (List.toFinset_card_of_nodup nb).trans checked_partition.2.1

theorem portfolio_iff_both :
    Resolves portfolioRows ↔ Resolves keys ∧ Resolves remaining := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (checked_partition.2.2.2.1 k (List.mem_append.mpr (Or.inl hk))),
      fun k hk => h k (checked_partition.2.2.2.1 k (List.mem_append.mpr (Or.inr hk)))⟩
  · rintro ⟨h,g⟩ k hk
    exact Extra.join h g k (checked_partition.2.2.2.2 k hk)

theorem portfolio_iff_remaining (proved : TemplatePermanent) :
    Resolves portfolioRows ↔ Resolves remaining :=
  portfolio_iff_both.trans ⟨And.right,fun h => ⟨assignments_resolve proved,h⟩⟩

theorem outside_iff_remaining (proved : TemplatePermanent) :
    (∀ k ∈ Extra.outsideAfterForest, PermanentKey k) ↔
      Resolves Extra.determinantRows ∧ Resolves Extra.adaptiveRows ∧ Resolves remaining := by
  rw [Extra.outside_iff_packets, portfolio_iff_remaining proved]

open Lean Elab Command in
run_cmd do
  for decl in #[``point_2028, ``permanent_of_assignment, ``point_bindings, ``aligned,
      ``assignments_resolve, ``checked_partition, ``partition, ``portfolio_iff_both,
      ``portfolio_iff_remaining, ``outside_iff_remaining] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio2028
