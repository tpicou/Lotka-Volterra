-- Testing the A coordinate at H requires neither the high bit nor the low bit.
import Maths.SixSpeciesClassification.Hybrid.ADFaces
import Maths.SixSpeciesClassification.Hybrid.ADFinal
import Maths.SixSpeciesClassification.JointRecords

/-! Test a combined record directly, even if it is formed from a partial list.
These are the two particular record unions singled out for the A to D argument.
Other unions can use the same test if their occupied masks and flags suffice. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD.Records
open Maths.Counterexample CondensedReturns
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes)
open Joint60Support (Species)
open Joint60Support.Species Row
open Raw (Point index key)
open AD.Faces (mask Signs Compatible)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def species : List Species := [A,B,C,D,E,F]

def rows : List Row := [U,V,R,S,L,H,J]

def flag (d : Record) (s : Mask) (i : Fin 6) : Role → Bool
  | .up => d.high.testBit (64*i.val+s.val)
  | .weak => d.low.testBit (64*i.val+s.val)
  | .absent | .resident => true

def checkRow (pt : Point) (d : Record) (j : Row) : Bool :=
  decide (d.scope.testBit (mask pt j).val = true →
    (species.all fun i => flag d (mask pt j) (index pt i) (cell j i)) = true)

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

theorem compatible (pt : Point) {d : Record} (tests : check pt d = true)
    (agree : d.agrees (positive σ Q r))
    (v : LocalMixture σ Q r d) : Compatible pt v.toWeightedFaces := by
  obtain ⟨inside,ok⟩ := Bool.and_eq_true_iff.mp tests
  constructor
  · intro s hs
    obtain ⟨j,_,eq⟩ := List.mem_map.mp (of_decide_eq_true inside s (v.inside s hs))
    exact ⟨j,eq⟩
  · intro j hj i
    have yes := List.all_eq_true.mp ok j (by cases j <;> decide)
    unfold checkRow at yes
    have bits := of_decide_eq_true yes (v.inside _ hj)
    exact read_flag agree (mask pt j) (index pt i) (cell j i)
      (Faces.marks pt j i) (List.all_eq_true.mp bits i (by cases i <;> decide))

theorem excludes {pt : Point} (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    {d : Record} (tests : check pt d = true)
    (agree : d.agrees (positive σ Q r)) (v : LocalMixture σ Q r d) : False :=
  Table.excludes (Raw.normalized h (Faces.table v.toWeightedFaces (compatible pt tests agree v)))

def selected : Point → List Record
  | .p1442 =>
    [ ⟨0x44102014000000,0xefee33220000ff5f0000ffff00b300ff00ff00ff0b0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5f4fcffffccecffffccccffffafaabbaaaaaaaaaa⟩,
      ⟨0x4410201c000000,0xefee33220000ff5f0000ffff00b300ff00ff00ff0b0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5f4fcffffccecffffccccffffafaebbaaaaaaaaaa⟩ ]
  | .p1743 =>
    [ ⟨0x500004810004000,0xff00bafa0000f7000000ff0000f700f700ff00ff080f0f0f0f0f0f0f23003232000030004405450555555555,0xffffffff00054505ffff08ffffff00ffff00ff08ff00ff00f1f0f0f0f0f0f0f0cccdcccddfffccffbaaabafaaaaaaaaa⟩,
      ⟨0x500004830004000,0xff00bafa0000f7000000ff0000f700f700ff00ff080f0f0f0f0f0f0f23003232000030004405450555555555,0xffffffff00054505ffff08ffffff00ffff00ff08ff00ff00f1f0f0f0f0f0f0f0cccdcccddfffccffbbaabafaaaaaaaaa⟩ ]

theorem checked (pt : Point) : check pt (combine (selected pt)) = true := by
  cases pt <;> decide +kernel

theorem excludes_selected (pt : Point) (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (agree : (combine (selected pt)).agrees (positive σ Q r)) :
    LocalMixture σ Q r (combine (selected pt)) → False :=
  excludes h (checked pt) agree


open Lean Elab Command in
run_cmd do
  for decl in #[``read_flag, ``compatible, ``excludes, ``checked, ``excludes_selected] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.AD.Records
