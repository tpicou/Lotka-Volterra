import Maths.SixSpeciesClassification.Hybrid.LastThreePrimaries

/-! Prefix blockers and saturation witnesses each occupy a 192-slot
interval. The numbering erases the bit of the missing species. Separate
ids distinguish the proper branch and its six missing-coordinate flags. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
open Maths.Counterexample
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

def absentMasks (i : Species) : List Mask := faces.filter fun s => !resident s i

theorem absent_iff (s : Mask) (i : Species) :
    s ∈ absentMasks i ↔ i ∉ maskFace s.val := by
  have masks : ∀ (m : Mask) (j : Species), resident m j = false → m.val < 63 := by decide +kernel
  simp only [absentMasks,List.mem_filter,ProfileAUVWInterpretation.mem_faces,
    Bool.not_eq_true',present_iff]
  cases eq : resident s i
  · simp [masks s i eq]
  · simp

def slot (i : Species) (s : Mask) : Nat :=
  32*i.val + s.val % (2^i.val) + s.val / (2*2^i.val) * 2^i.val

def unpack (n : Nat) : Species × Mask :=
  let i : Species := Fin.ofNat 6 (n/32)
  let m := n%32
  (i,Fin.ofNat 64 (m % (2^i.val) + m / (2^i.val) * (2*2^i.val)))

theorem numbering : ∀ (i : Species) (s : Mask), resident s i = false →
    slot i s < 192 ∧ unpack (slot i s) = (i,s) := by decide +kernel

theorem slot_valid {s : Mask} {i : Species} (h : s ∈ absentMasks i) :
    slot i s < 192 ∧ unpack (slot i s) = (i,s) :=
  numbering i s (by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp h).2)

structure Layout where
  proper : Nat
  first : Nat
  sat : Nat
  large : 60501 ≤ proper
  separate : proper < first
  apart : first + 192 ≤ sat

def Blocker (B : Interaction) (r : State) (i : Species) (s : Mask) : Prop :=
  feasible B r (maskFace s.val) ∧ rate B r (maskFace s.val) i ≤ 0 ∧
    Hybrid.chosen B r ⊆ maskFace s.val

def Losing (B : Interaction) (r : State) (w : Face → ℝ) (i : Species) (s : Mask) : Prop :=
  0 < w (maskFace s.val) ∧ rate B r (maskFace s.val) i < 0

variable (d : Layout)

def helper (B : Interaction) (r : State) (a : Face → Prop) (w : Face → ℝ) (v : Nat → Prop)
    (n : Nat) : Prop :=
  if n = d.proper then ∀ S, w S = 0
  else if d.first ≤ n ∧ n < d.first + 192 then
    let z := unpack (n-d.first)
    Blocker B r z.1 z.2
  else if d.sat ≤ n ∧ n < d.sat + 6 then
    ∀ S, a S → Fin.ofNat 6 (n-d.sat) ∉ S
  else if d.sat + 6 ≤ n ∧ n < d.sat + 198 then
    let z := unpack (n-(d.sat+6))
    Losing B r w z.1 z.2
  else v n

structure Aux (B : Interaction) (r : State) (a : Face → Prop) (w : Face → ℝ) (v : Nat → Prop) :
    Prop where
  flag : v d.proper ↔ ∀ S, w S = 0
  block : ∀ i, ∀ s ∈ absentMasks i, v (d.first + slot i s) ↔ Blocker B r i s
  miss : ∀ i : Species, v (d.sat + i.val) ↔ ∀ S, a S → i ∉ S
  loss : ∀ i, ∀ s ∈ absentMasks i, v (d.sat + 6 + slot i s) ↔ Losing B r w i s

def Free (n : Nat) : Prop :=
  n ≠ d.proper ∧ (n < d.first ∨ d.first + 192 ≤ n) ∧ (n < d.sat ∨ d.sat + 198 ≤ n)

theorem helper_free {n : Nat} (h : Free d n) : helper d B r a w v n ↔ v n := by
  unfold Free at h
  rw [helper,ite_eq_right h.1,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem below_free {n : Nat} (hn : n < 60501) : Free d n := by
  have large := d.large
  have sep := d.separate
  have gap := d.apart
  unfold Free
  omega

theorem helper_spec : Aux d B r a w (helper d B r a w v) := by
  have sep := d.separate
  have gap := d.apart
  constructor
  · rw [helper,ite_eq_left rfl]
  · intro i s hs
    obtain ⟨bound,eq⟩ := slot_valid hs
    rw [helper,ite_eq_right (by omega),ite_eq_left (by omega)]
    simp [eq]
  · intro i
    rw [helper,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    have eq : Fin.ofNat 6 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [Nat.add_sub_cancel_left,eq]
  · intro i s hs
    obtain ⟨bound,eq⟩ := slot_valid hs
    rw [helper,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp [eq]

theorem extend_aux (p : Primaries B r a w v) :
    ∃ u, (∀ n, Free d n → (u n ↔ v n)) ∧ Primaries B r a w u ∧ Aux d B r a w u :=
  ⟨helper d B r a w v,fun _ h => helper_free d h,
    p.of_agree fun _ hn => helper_free d (below_free d hn),helper_spec d⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``absent_iff,``numbering,``slot_valid,``helper_free,``below_free,``helper_spec,``extend_aux] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
