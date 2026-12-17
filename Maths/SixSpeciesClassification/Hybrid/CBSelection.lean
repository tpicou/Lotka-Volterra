import Maths.SixSpeciesClassification.Hybrid.CBFaces
import Maths.SixSpeciesClassification.SaturatedCompensation

/-! Signs on an exact set of occupied masks. A forced loss is read
only when all possible compensating masks have been accounted for.
The weighted inequalities remain available in every case. -/

namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB
open Joint60Support (Species)
open Joint60Support.Species
open ExtraBE (Parameters rate Fits)
open CondensedReturns (Record)
open ProfileAUVWMixtures (Mask resident)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false

structure Chart where
  pt : Raw.Point
  d : Record
  rows : List Mask

structure Reads (c : Chart) (p : Parameters) (t : ℝ) (w : Mask → ℝ)
    (x : Mask → Pop) (P : Mask → Fin 6 → Prop) : Prop where
  law : FaceLaw c.pt p t w x P
  agree : c.d.agrees P
  here : ∀ s, s ∈ c.rows ↔ 0 < w s

def species : List Species := [A,B,C,D,E,F]

namespace Chart

def lives (c : Chart) (s : Mask) (i : Species) : Bool :=
  resident s (Raw.index c.pt i)

def up (c : Chart) (s : Mask) (i : Species) : Bool :=
  !c.lives s i && c.d.high.testBit (64 * (Raw.index c.pt i).val + s.val)

def safe (c : Chart) (s : Mask) (i : Species) : Bool := c.lives s i || c.up s i

def weak (c : Chart) (s : Mask) (i : Species) : Bool :=
  c.lives s i || c.d.low.testBit (64 * (Raw.index c.pt i).val + s.val) ||
    c.rows.all (fun u => u == s || c.safe u i)

def viable (c : Chart) : Bool := !c.rows.isEmpty &&
  species.all (fun i => !(c.rows.any fun s => c.up s i) || c.rows.any fun u => !c.safe u i)

end Chart

variable {c : Chart} {p : Parameters} {t : ℝ} {w : Mask → ℝ}
  {x : Mask → Pop} {P : Mask → Fin 6 → Prop} {s : Mask}

namespace Reads

theorem live (h : Reads c p t w x P) (hs : s ∈ c.rows) (i : Species)
    (a : c.lives s i = true) : 0 < x s i ∧ growth p t (x s) i = 0 :=
  h.law.live s ((h.here s).mp hs) i a

theorem zero (h : Reads c p t w x P) (hs : s ∈ c.rows) (i : Species)
    (a : c.lives s i = false) : x s i = 0 :=
  h.law.off s ((h.here s).mp hs) i a

theorem nn (h : Reads c p t w x P) (hs : s ∈ c.rows) (i : Species) : 0 ≤ x s i := by
  cases a : c.lives s i with
  | true => exact (h.live hs i a).1.le
  | false => exact le_of_eq (h.zero hs i a).symm

theorem up (h : Reads c p t w x P) (hs : s ∈ c.rows) (i : Species)
    (a : c.up s i = true) : x s i = 0 ∧ 0 < growth p t (x s) i := by
  obtain ⟨off,bit⟩ := Bool.and_eq_true_iff.mp a
  have z : c.lives s i = false := by simpa using off
  exact ⟨h.zero hs i z, (h.law.flags s ((h.here s).mp hs) i).mp
    ((h.agree s (Raw.index c.pt i) z).1 bit)⟩

theorem safe (h : Reads c p t w x P) (hs : s ∈ c.rows) (i : Species)
    (a : c.safe s i = true) : 0 ≤ growth p t (x s) i := by
  rcases Bool.or_eq_true_iff.mp a with l | u
  · exact le_of_eq (h.live hs i l).2.symm
  · exact (h.up hs i u).2.le

theorem loss (h : Reads c p t w x P) (hs : s ∈ c.rows) (i : Species)
    (a : 0 < growth p t (x s) i) : ∃ u ∈ c.rows, growth p t (x u) i < 0 := by
  obtain ⟨u,hu,neg⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
    w (fun u => growth p t (x u) i) h.law.nn (h.law.mean i) s ((h.here s).mp hs) a
  exact ⟨u,(h.here u).mpr hu,neg⟩

theorem weak (h : Reads c p t w x P) (hs : s ∈ c.rows) (i : Species)
    (a : c.weak s i = true) : growth p t (x s) i ≤ 0 := by
  cases z : c.lives s i with
  | true => exact (h.live hs i z).2.le
  | false =>
    apply le_of_not_gt
    intro pos
    rcases Bool.or_eq_true_iff.mp a with b | b
    · rcases Bool.or_eq_true_iff.mp b with r | l
      · exact Bool.false_ne_true (z.symm.trans r)
      exact (h.agree s (Raw.index c.pt i) z).2 l
        ((h.law.flags s ((h.here s).mp hs) i).mpr pos)
    obtain ⟨u,hu,neg⟩ := h.loss hs i pos
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp b u hu) with same | safe
    · have e : u = s := by simpa using same
      subst u
      exact pos.not_ge neg.le
    exact neg.not_ge (h.safe hu i safe)

theorem viable (h : Reads c p t w x P) : c.viable = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · obtain ⟨u,hu⟩ := h.law.occupied
    have a := (h.here u).mpr hu
    cases z : c.rows with
    | nil => simp [z] at a
    | cons => rfl
  intro i _
  apply Bool.or_eq_true_iff.mpr
  by_cases b : (c.rows.any fun u => c.up u i) = true
  · obtain ⟨u,hu,rise⟩ := List.any_eq_true.mp b
    obtain ⟨v,hv,neg⟩ := h.loss hu i (h.up hu i rise).2
    refine .inr (List.any_eq_true.mpr ⟨v,hv,?_⟩)
    have no : c.safe v i ≠ true := fun e => neg.not_ge (h.safe hv i e)
    simpa using no
  · exact .inl (by simpa using b)

end Reads

def candidates (d : Record) : List Mask :=
  (List.finRange 64).filter fun s => d.scope.testBit s.val

def parts : List Mask → List (List Mask)
  | [] => [[]]
  | s :: ss =>
    let a := parts ss
    a ++ a.map (List.cons s)

theorem filter_mem_parts (ss : List Mask) (f : Mask → Bool) :
    ss.filter f ∈ parts ss := by
  induction ss with
  | nil => simp [parts]
  | cons u us ih =>
    rw [parts]
    apply List.mem_append.mpr
    cases z : f u with
    | false => exact .inl (by simpa [z] using ih)
    | true => exact .inr (List.mem_map.mpr ⟨_,ih,by simp [z]⟩)

def accepted (test : Chart → Bool) (pt : Raw.Point) (d : Record) : Bool :=
  (parts (candidates d)).all fun xs =>
    let chart : Chart := ⟨pt,d,xs⟩
    !chart.viable || test chart

theorem select {pt : Raw.Point} {d : Record} {test : Chart → Bool}
    (ok : accepted test pt d = true)
    (law : FaceLaw pt p t w x P) (agree : d.agrees P)
    (inside : ∀ u, 0 < w u → d.scope.testBit u.val = true) :
    ∃ chart, Reads chart p t w x P ∧ test chart = true := by
  let f := fun u => decide (0 < w u)
  let chart : Chart := ⟨pt,d,(candidates d).filter f⟩
  have here (u : Mask) : u ∈ chart.rows ↔ 0 < w u := by
    change u ∈ (candidates d).filter f ↔ _
    rw [List.mem_filter]
    constructor
    · exact fun hu => of_decide_eq_true hu.2
    intro hu
    have full : ∀ a : Mask, a ∈ List.finRange 64 := by decide +kernel
    exact ⟨List.mem_filter.mpr ⟨full u,inside u hu⟩,decide_eq_true hu⟩
  have r : Reads chart p t w x P := ⟨law,agree,here⟩
  refine ⟨chart,r,?_⟩
  have t : (!chart.viable || test chart) = true :=
    List.all_eq_true.mp ok chart.rows (filter_mem_parts (candidates d) f)
  simpa [r.viable] using t

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``Reads.live, ``Reads.zero, ``Reads.nn, ``Reads.up, ``Reads.safe, ``Reads.loss, ``Reads.weak, ``Reads.viable, ``filter_mem_parts, ``select] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraCB
