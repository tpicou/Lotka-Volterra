import Maths.SixSpeciesClassification.Hybrid.LastThreeDynamic
import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic

/-! Signs of the oriented determinant in a selected dynamic frame.
The fifth fixed column can be the growth vector. Off-set units occur
among the fixed columns so their coefficients vanish exactly. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Signed
open Maths.Counterexample
open Coverage.Points (Key)
open MinorSigns (Five unitCode interactionCode appendColumn)
open MinorLinks (Dictionary Link test)
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWGeometry (present_iff)
open ProfileAUVWClauses (Atom flag faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v u : Nat → Prop}

structure Frame where
  axes : Mask
  cols : Nat
  rev : Bool
  deriving DecidableEq

def Frame.P (f : Frame) := maskFace f.axes.val
def Frame.H (f : Frame) : Five := fun j => Fin.ofNat 13 (f.cols / (13^j.val))
def Frame.d (f : Frame) : ℝ := if f.rev then -1 else 1

def E (B : Interaction) (r : State) (f : Frame) (i : Species) :=
  Dynamic.form B r f.H f.d (unitCode i)
def C (B : Interaction) (r : State) (f : Frame) (i : Species) :=
  Dynamic.form B r f.H f.d (interactionCode i)
def D (B : Interaction) (r : State) (f : Frame) :=
  Dynamic.form B r f.H f.d 12

structure Certificate where
  frame : Frame
  link : Fin 13 → Bool → Nat

def unit (c : Certificate) (i : Species) := c.link (unitCode i) false
def col (c : Certificate) (i : Species) (neg : Bool) := c.link (interactionCode i) neg
def rhs (c : Certificate) (neg : Bool) := c.link 12 neg

def linked (k : Key) (t : Dictionary) (first : Nat) (c : Certificate)
    (i : Fin 13) (neg : Bool) : Bool :=
  let id := c.link i neg
  let f := c.frame
  let h := appendColumn f.H i
  decide (id < first) &&
    MinorLinks.check k t h (if f.rev then !neg else neg) ⟨id,Trace414.position h⟩

def checked (k : Key) (t : Dictionary) (first : Nat) (c : Certificate) : Bool :=
  (List.finRange 6).all (fun i =>
    (if resident c.frame.axes i then linked k t first c (unitCode i) false
     else (List.finRange 5).any fun j => c.frame.H j == unitCode i) &&
    linked k t first c (interactionCode i) false && linked k t first c (interactionCode i) true) &&
    linked k t first c 12 false && linked k t first c 12 true

structure Signs (B : Interaction) (r : State) (c : Certificate) (v : Nat → Prop) : Prop where
  omitted : ∀ i, i ∉ c.frame.P → ∃ j, c.frame.H j = unitCode i
  basis : ∀ i ∈ c.frame.P, test v (unit c i) ↔ 0 < E B r c.frame i
  gain : ∀ i, test v (col c i false) ↔ 0 < C B r c.frame i
  loss : ∀ i, test v (col c i true) ↔ C B r c.frame i < 0
  pos : test v (rhs c false) ↔ 0 < D B r c.frame
  neg : test v (rhs c true) ↔ D B r c.frame < 0

variable {k : Key} {t : Dictionary} {first : Nat} {c : Certificate}

theorem linked_sound (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits k B)
    (h : MinorLinks.Binds t v B r) (keep : ∀ n < first, u n ↔ v n)
    (i : Fin 13) (neg : Bool) (ok : linked k t first c i neg = true) :
    test u (c.link i neg) ↔ MinorSigns.strict (Dynamic.form B r c.frame.H c.frame.d i) neg := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at ok
  have base := MinorLinks.check_sound diag fit h _ _ _ ok.2
  have eq : test u (c.link i neg) ↔ test v (c.link i neg) := by
    unfold test
    split_ifs <;> first | rfl | exact keep _ ok.1
  rw [eq,base,Dynamic.form,Frame.d]
  cases hrev : c.frame.rev <;> cases neg <;> simp [MinorSigns.strict]

theorem signs (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits k B)
    (h : MinorLinks.Binds t v B r) (keep : ∀ n < first, u n ↔ v n)
    (ok : checked k t first c = true) : Signs B r c u := by
  simp only [checked,List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true] at ok
  have good := ok.1.1
  refine ⟨?_,?_,fun i => linked_sound diag fit h keep _ false (good i).1.2,
    fun i => linked_sound diag fit h keep _ true (good i).2,
    linked_sound diag fit h keep _ false ok.1.2,
    linked_sound diag fit h keep _ true ok.2⟩
  · intro i hi
    have test := (good i).1.1
    rw [ite_eq_right (mt (present_iff c.frame.axes i).mpr hi)] at test
    obtain ⟨j,_,eq⟩ := List.any_eq_true.mp test
    exact ⟨j,beq_iff_eq.mp eq⟩
  · intro i hi
    have test := (good i).1.1
    rw [ite_eq_left ((present_iff c.frame.axes i).mp hi)] at test
    exact linked_sound diag fit h keep _ false test

open Lean Elab Command in
run_cmd do
  for decl in #[``linked_sound,``signs] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Signed
