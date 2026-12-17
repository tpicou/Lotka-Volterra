import Maths.SixSpeciesClassification.Hybrid.ExtraBEFaces
import Maths.SixSpeciesClassification.Hybrid.Joint60Cover

/-! A finite record test for the ten-row law. Every occupied support
comes from some selected record. Reading that one record suffices for
its signs, even if other records have different scope or flags. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBE.Records
open Maths.Counterexample CondensedReturns
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes)
open Joint60Support (Species)
open Joint60Support.Species Row
open Raw (Point index key)
open ExtraBE.Faces (mask Signs Compatible)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def species : List Species := [A,B,C,D,E,F]

def rows : List Row := [U,V,R,S,L,M,W,N,J,W0]

def flag (d : Record) (s : Mask) (i : Fin 6) : Role → Bool
  | .up => d.high.testBit (64*i.val+s.val)
  | .weak => d.low.testBit (64*i.val+s.val)
  | .absent | .resident => true

def checkRow (pt : Point) (d : Record) (j : Row) : Bool :=
  decide (d.scope.testBit (mask pt j).val = true →
    (species.all fun i => flag d (mask pt j) (index pt i) (cell j i)) = true ∧
    (j = W0 → flag d (mask pt W0) (index pt A) .up = true ∨
      flag d (mask pt W0) (index pt C) .up = true))

def check (pt : Point) (d : Record) : Bool :=
  decide (∀ s : Mask, d.scope.testBit s.val = true → s ∈ rows.map (mask pt)) &&
    rows.all (checkRow pt d)

theorem read_flag {P : Mask → Fin 6 → Prop} {d : Record} (agree : d.agrees P)
    (s : Mask) (i : Fin 6) (a : Role)
    (status : resident s i = decide (a = .resident))
    (bit : flag d s i a = true) : Signs a (P s i) := by
  cases a with
  | resident => exact True.intro
  | absent => exact True.intro
  | up => exact (agree s i (by simpa using status)).1 bit
  | weak => exact (agree s i (by simpa using status)).2 bit

variable {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}

/-- This works on any sublist. In particular the selected records need not
be maximal or closed, and a zero-mass support need not occur at all. -/
theorem compatible (pt : Point) {ds : List Record} (tests : ds.all (check pt) = true)
    (agree : (combine ds).agrees (positive σ Q r))
    (v : LocalMixture σ Q r (combine ds)) : Compatible pt v.toWeightedFaces := by
  have findRecord (s : Mask) (hs : 0 < v.w s) :
      ∃ d : Record, check pt d = true ∧ d.agrees (positive σ Q r) ∧
        d.scope.testBit s.val = true := by
    obtain ⟨d,hd,scope⟩ := (combine_scope ds s).mp (v.inside s hs)
    exact ⟨d,List.all_eq_true.mp tests d hd,Joint60Cover.agrees_of_mem agree hd,scope⟩
  have row (j : Row) (hj : 0 < v.w (mask pt j)) :
      ∃ d : Record, d.agrees (positive σ Q r) ∧ checkRow pt d j = true ∧
        d.scope.testBit (mask pt j).val = true := by
    obtain ⟨d,ok,a,scope⟩ := findRecord (mask pt j) hj
    unfold check at ok
    have all := (Bool.and_eq_true_iff.mp ok).2
    exact ⟨d,a,List.all_eq_true.mp all j (by cases j <;> decide),scope⟩
  constructor
  · intro s hs
    obtain ⟨d,ok,_,scope⟩ := findRecord s hs
    unfold check at ok
    have inside := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨j,_,eq⟩ := List.mem_map.mp (inside s scope)
    exact ⟨j,eq⟩
  · intro j hj i
    obtain ⟨d,a,ok,scope⟩ := row j hj
    unfold checkRow at ok
    have bits := (of_decide_eq_true ok scope).1
    exact read_flag a (mask pt j) (index pt i) (cell j i)
      (Faces.marks (Raw.layout pt) j i)
      (List.all_eq_true.mp bits i (by cases i <;> decide))
  · intro h0
    obtain ⟨d,a,ok,scope⟩ := row W0 h0
    have absentA : resident (mask pt W0) (index pt A) = false :=
      Faces.marks (Raw.layout pt) W0 A
    have absentC : resident (mask pt W0) (index pt C) = false :=
      Faces.marks (Raw.layout pt) W0 C
    unfold checkRow at ok
    rcases (of_decide_eq_true ok scope).2 rfl with left | right
    · exact .inl ((a _ _ absentA).1 left)
    · exact .inr ((a _ _ absentC).1 right)

theorem excludes {pt : Point} (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    {ds : List Record} (tests : ds.all (check pt) = true)
    (agree : (combine ds).agrees (positive σ Q r))
    (v : LocalMixture σ Q r (combine ds)) : False :=
  Faces.excludes h v.toWeightedFaces (compatible pt tests agree v)

inductive Selection
  | p247
  | p287
  | p432
  | p826
  | p901
  | p1810
  | p433
  | p888
  deriving DecidableEq

def point : Selection → Point
  | .p247 => .p247
  | .p287 => .p287
  | .p432 => .p432
  | .p826 => .p826
  | .p901 => .p901
  | .p1810 => .p1810
  | .p433 => .p433
  | .p888 => .p888

/-- Literal lists in the order used by the corresponding marked-return
proofs. Each point conclusion checks its list against those proofs. -/
def records : Selection → List Record
  | .p247 =>
    [ ⟨0x208120010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩,
      ⟨0x8120010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩,
      ⟨0x8180010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩,
      ⟨0x81a0010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩,
      ⟨0x8580010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩ ]
  | .p287 =>
    [ ⟨0x408140010200000,0xff5fffff0000efaa0000332200f500ff00ff00ff0f0a03000302000033033333000000005515555500555555,0xffffffff00200000ffff1011ffff0055ff08ff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabbaaaaaa⟩,
      ⟨0x4140010200000,0xff5fffff0000efee0000332200f100ff00ff00ff0f0e03000302000033133333000000005055555500555555,0xffffffff00200000ffff1011ffff0055ff0cff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabbaaaaaa⟩,
      ⟨0x44140010200000,0xff5fffff0000efee0000332200f100ff00ff00ff0f0e03000302000033133333000000005051555500555555,0xffffffff00200000ffff1011ffff0055ff04ff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabbaaaaaa⟩,
      ⟨0x44180010200000,0xff5fffff0000efee0000332200f100ff00ff00ff0f0e03000302000033133333000000005051555500555555,0xffffffff00200000ffff1011ffff0055ff04ff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaeaaaabbaaaaaa⟩,
      ⟨0x441c0010200000,0xff5fffff0000efee0000332200f100ff00ff00ff0f0e03000302000033133333000000005051555500555555,0xffffffff00200000ffff1011ffff0055ff04ff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaeaaaabbaaaaaa⟩,
      ⟨0x44380010200000,0xff5fffff0000efee0000332200f100ff00ff00ff0f0e03000302000033133333000000005051555500555555,0xffffffff00200000ffff1011ffff0055ff04ff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaeaaaabbaaaaaa⟩,
      ⟨0x8140010200000,0xff5fffff0000efaa0000332200f100ff00ff00ff0b0a03000302000033033333000000005015555500555555,0xffffffff00200000ffff1011ffff0055ff08ff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabbaaaaaa⟩,
      ⟨0x8180010200000,0xff5fffff0000efaa0000332200f100ff00ff00ff0b0a03000302000033033333000000005015555500555555,0xffffffff00200000ffff1011ffff0055ff08ff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabbaaaaaa⟩,
      ⟨0x81c0010200000,0xff5fffff0000efaa0000332200f100ff00ff00ff0b0a03000302000033033333000000005015555500555555,0xffffffff00200000ffff1011ffff0055ff08ff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabbaaaaaa⟩,
      ⟨0x8380010200000,0xff5fffff0000efaa0000332200f100ff00ff00ff0b0a03000302000033033333000000005015555500555555,0xffffffff00200000ffff1011ffff0055ff08ff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabbaaaaaa⟩,
      ⟨0xc140010200000,0xff5fffff0000efee0000332200f100ff00ff00ff0b0a03000302000033033333000000005015555500555555,0xffffffff00200000ffff1011ffff0055ff0cff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabbaaaaaa⟩ ]
  | .p432 =>
    [ ⟨0x44102014000000,0xefee33220000ff5f0000ffff00f300ff00ff00ff0f0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffafaabbaaaaaaaaaa⟩,
      ⟨0x44102018000000,0xefee33220000ff5f0000ffff00f300ff00ff00ff0f0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffafaebbaaaaaaaaaa⟩,
      ⟨0x4410201c000000,0xefee33220000ff5f0000ffff00f300ff00ff00ff0f0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffafaebbaaaaaaaaaa⟩,
      ⟨0x44102038000000,0xefee33220000ff5f0000ffff00f300ff00ff00ff0f0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffafaebbaaaaaaaaaa⟩ ]
  | .p826 =>
    [ ⟨0x48104012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
      ⟨0x8104012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
      ⟨0x8108012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
      ⟨0x810c012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
      ⟨0x8308012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩ ]
  | .p901 =>
    [ ⟨0x1100006004400000,0xffae00ee0000dfdf0000ffff00df000000ff00000f0e000e000c000030303333333333335050111155555555,0xffffffff00501111ffff0020ffff0000ff20ffffff00fffff0f0f1f1fff0ffffcdccccccccccccccaaaeaaeeaaaaaaaa⟩,
      ⟨0x1100006008400000,0xffae00ee0000dfdf0000ffff00df000000ff00000f0e000e000c000030303333333333335050111155555555,0xffffffff00501111ffff0020ffff0000ff20ffffff00fffff0f0f1f1fff0ffffcdccccccccccccccabaeaaeeaaaaaaaa⟩,
      ⟨0x1100006008c00000,0xffae00ee0000dfdf0000ffff00df000000ff00000f0e000e000c000030303333333333335050111155555555,0xffffffff00501111ffff0020ffff0000ff20ffffff00fffff0f0f1f1fff0ffffcdccccccccccccccabaeaaeeaaaaaaaa⟩,
      ⟨0x110000600c400000,0xffae00ee0000dfdf0000ffff00df000000ff00000f0e000e000c000030303333333333335050111155555555,0xffffffff00501111ffff0020ffff0000ff20ffffff00fffff0f0f1f1fff0ffffcdccccccccccccccabaeaaeeaaaaaaaa⟩ ]
  | .p1810 =>
    [ ⟨0x50040814000000,0xfbfa0f0a0000ff770000ffff00cc00ff00ff00ff0f0700000f0f000033320302030000004444005555555555,0xffffffff04040055ffff0008ffff0000ff10ff00ff00ff00f0f8fffff0f0ffffccccccddfcfcffffaaaaaeaaaaaaaaaa⟩,
      ⟨0x50040824000000,0xfbfa0f0a0000ff770000ffff00cc00ff00ff00ff0f0700000f0f000033320302030000004444005555555555,0xffffffff04040055ffff0008ffff0000ff10ff00ff00ff00f0f8fffff0f0ffffccccccddfcfcffffaabaaeaaaaaaaaaa⟩,
      ⟨0x5004082c000000,0xfbfa0f0a0000ff770000ffff00cc00ff00ff00ff0f0700000f0f000033320302030000004444005555555555,0xffffffff04040055ffff0008ffff0000ff10ff00ff00ff00f0f8fffff0f0ffffccccccddfcfcffffaabaaeaaaaaaaaaa⟩,
      ⟨0x50040834000000,0xfbfa0f0a0000ff770000ffff00cc00ff00ff00ff0f0700000f0f000033320302030000004444005555555555,0xffffffff04040055ffff0008ffff0000ff10ff00ff00ff00f0f8fffff0f0ffffccccccddfcfcffffaabaaeaaaaaaaaaa⟩ ]
  | .p433 =>
    [ ⟨0x44102014000000,0xefee33220000ff5f0000ffff00f000ff00ff00ff0f0e03020300000033130000333300005050005555555555,0xffffffff10100055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffabaabbaaaaaaaaaa⟩,
      ⟨0x44102018000000,0xefee33220000ff5f0000ffff00f000ff00ff00ff0f0e03020300000033130000333300005050005555555555,0xffffffff10100055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffabaebbaaaaaaaaaa⟩,
      ⟨0x4410201c000000,0xefee33220000ff5f0000ffff00f000ff00ff00ff0f0e03020300000033130000333300005050005555555555,0xffffffff10100055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffabaebbaaaaaaaaaa⟩,
      ⟨0x44102038000000,0xefee33220000ff5f0000ffff00f000ff00ff00ff0f0e03020300000033130000333300005050005555555555,0xffffffff10100055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffabaebbaaaaaaaaaa⟩ ]
  | .p888 =>
    [ ⟨0x44102014000000,0xefee33220000ff5f0000ffff00f000ff00ff00ff0f0e03020300000033130000333300005050005555555555,0xffffffff10100055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffaaaabaaaaaaaaaaa⟩,
      ⟨0x44102018000000,0xefee33220000ff5f0000ffff00f000ff00ff00ff0f0e03020300000033130000333300005050005555555555,0xffffffff10100055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffaaaebaaaaaaaaaaa⟩,
      ⟨0x4410201c000000,0xefee33220000ff5f0000ffff00f000ff00ff00ff0f0e03020300000033130000333300005050005555555555,0xffffffff10100055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffaaaebaaaaaaaaaaa⟩,
      ⟨0x44102038000000,0xefee33220000ff5f0000ffff00f000ff00ff00ff0f0e03020300000033130000333300005050005555555555,0xffffffff10100055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffaaaebaaaaaaaaaaa⟩ ]

def entry (p : Selection) : Entry := ⟨key (point p), records p⟩

theorem valid (p : Selection) : (entry p).valid = true := by
  cases p <;> decide +kernel

theorem checked (p : Selection) : (records p).all (check (point p)) = true := by
  cases p <;> decide +kernel

/-- The two input proofs are the proper-facet and marked-return
refutations for exactly this signed key and record list. -/
theorem permanent (p : Selection)
    (facet : ∀ v, ¬ CondensedFacetRules.Valid (key (point p)).1 (key (point p)).2 v)
    (returns : Refuted (key (point p)).1 (key (point p)).2 (records p))
    (Q : Interaction) (matchesQ : Realizes (key (point p)).1 (key (point p)).2 Q) :
    Maths.LotkaVolterra.QualitativelyPermanent Q := by
  refine qualitative_of_joint_exclusion (entry p) facet ?_ returns (valid p) ?_ Q matchesQ
  · cases p <;> decide +kernel
  intro B r q signs _ _ _ ds _ sub _ _ agree v _
  have tests : ds.all (check (point p)) = true :=
    List.all_eq_true.mpr fun d hd => List.all_eq_true.mp (checked p) d (sub.subset hd)
  exact excludes (pt := point p) (σ := Equiv.refl _) signs tests agree v

open Lean Elab Command in
run_cmd do
  for decl in #[``read_flag, ``compatible, ``excludes, ``valid, ``checked, ``permanent] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBE.Records
