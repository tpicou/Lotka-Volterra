import Maths.SixSpeciesClassification.Hybrid.LastThreeFrame

/-! Flags for the retained dynamic tests. The lookup witness gives a
single meaning to every fresh variable even when two frames share the
strict and loss variables for their common set of species. -/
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

abbrev supp (s : Mask) := maskFace s.val

inductive Tag where
  | strict (p : Mask)
  | loss (p s : Mask)
  | trigger (f : Frame)
  | allowed (f : Frame)
  | guard (f : Frame) (i : Species)
  | bad (f : Frame) (s : Mask)
  deriving DecidableEq

def Bad (B : Interaction) (r : State) (w : Face → ℝ) (f : Frame) (s : Mask) : Prop :=
  Dynamic.loss B r w f.P (supp s) ∧ ∃ i ∈ supp s, 0 < C B r f i

def read (B : Interaction) (r : State) (w : Face → ℝ) : Tag → Prop
  | .strict p => Dynamic.strict B r w (supp p)
  | .loss p s => Dynamic.loss B r w (supp p) (supp s)
  | .trigger f => Dynamic.positive B r w f.P f.H f.d
  | .allowed f => Dynamic.allowed B r w f.P f.H f.d
  | .guard f i => ¬ 0 < E B r f i
  | .bad f s => Bad B r w f s

def extend (first : Nat) (table : Nat → Tag) (B : Interaction) (r : State) (w : Face → ℝ)
    (v : Nat → Prop) (n : Nat) : Prop :=
  if n < first then v n else read B r w (table n)

def axes (c : Certificate) : List Species :=
  (List.finRange 6).filter fun i => resident c.frame.axes i

def out (c : Certificate) (s : Mask) : List Species := (axes c).filter fun i => !resident s i

def possible (c : Certificate) (s : Mask) : List Species :=
  (List.finRange 6).filter fun i => resident s i && col c i false != 0

def losses (c : Certificate) : List Mask := faces.filter fun s => !(out c s).isEmpty

def bads (c : Certificate) : List Mask := (losses c).filter fun s => !(possible c s).isEmpty

theorem axes_iff (c : Certificate) (i : Species) : i ∈ axes c ↔ i ∈ c.frame.P := by
  simp [axes,Frame.P,present_iff]

theorem out_iff (c : Certificate) (s : Mask) (i : Species) :
    i ∈ out c s ↔ i ∈ c.frame.P ∧ i ∉ supp s := by
  simp [out,axes_iff,supp,present_iff]

theorem possible_iff (c : Certificate) (s : Mask) (i : Species) :
    i ∈ possible c s ↔ i ∈ supp s ∧ col c i false ≠ 0 := by
  simp [possible,supp,present_iff]

theorem losses_mem {c : Certificate} {s : Mask} {i : Species} (hi : i ∈ out c s) :
    s ∈ losses c := by
  have mem := (Core.absent_iff s i).mpr ((out_iff c s i).mp hi).2
  refine List.mem_filter.mpr ⟨(List.mem_filter.mp mem).1,?_⟩
  cases h : out c s with
  | nil => rw [h] at hi; contradiction
  | cons => rfl

theorem bads_mem {c : Certificate} {s : Mask} {i : Species} (hs : s ∈ losses c)
    (hi : i ∈ possible c s) : s ∈ bads c := by
  refine List.mem_filter.mpr ⟨hs,?_⟩
  cases h : possible c s with
  | nil => rw [h] at hi; contradiction
  | cons => rfl

structure Panel where
  cert : Certificate
  rise : Nat
  loss : Mask → Nat
  pos : Nat
  allow : Nat
  guard : Species → Nat
  bad : Mask → Nat

abbrev Panel.f (p : Panel) := p.cert.frame

def fits (first : Nat) (table : Nat → Tag) (n : Nat) (tag : Tag) :=
  decide (first ≤ n ∧ table n = tag)

def verified (first : Nat) (table : Nat → Tag) (p : Panel) : Bool :=
  fits first table p.rise (.strict p.f.axes) &&
  fits first table p.pos (.trigger p.f) &&
  fits first table p.allow (.allowed p.f) &&
  (axes p.cert).all (fun i => fits first table (p.guard i) (.guard p.f i)) &&
  (losses p.cert).all (fun s => fits first table (p.loss s) (.loss p.f.axes s)) &&
  (bads p.cert).all (fun s => fits first table (p.bad s) (.bad p.f s))

structure Slots (B : Interaction) (r : State) (w : Face → ℝ) (p : Panel) (v : Nat → Prop) :
    Prop where
  rise : v p.rise ↔ Dynamic.strict B r w p.f.P
  pos : v p.pos ↔ Dynamic.positive B r w p.f.P p.f.H p.f.d
  allow : v p.allow ↔ Dynamic.allowed B r w p.f.P p.f.H p.f.d
  guard : ∀ i ∈ axes p.cert, v (p.guard i) ↔ ¬ 0 < E B r p.f i
  loss : ∀ s ∈ losses p.cert, v (p.loss s) ↔ Dynamic.loss B r w p.f.P (supp s)
  bad : ∀ s ∈ bads p.cert, v (p.bad s) ↔ Bad B r w p.f s

variable {first : Nat} {table : Nat → Tag} {p : Panel}

theorem read_of_fits {n : Nat} {tag : Tag} (h : fits first table n tag = true) :
    extend first table B r w v n ↔ read B r w tag := by
  have ok := of_decide_eq_true h
  rw [extend,ite_eq_right (not_lt.mpr ok.1),ok.2]

theorem fill (ok : verified first table p = true) :
    Slots B r w p (extend first table B r w v) := by
  simp only [verified,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨rise,pos⟩,allow⟩,guard⟩,loss⟩,bad⟩ := ok
  exact ⟨read_of_fits rise,read_of_fits pos,read_of_fits allow,fun i hi => read_of_fits (guard i hi),
    fun s hs => read_of_fits (loss s hs),fun s hs => read_of_fits (bad s hs)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``axes_iff,``out_iff,``possible_iff,``losses_mem,``bads_mem,``read_of_fits,``fill] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Signed
