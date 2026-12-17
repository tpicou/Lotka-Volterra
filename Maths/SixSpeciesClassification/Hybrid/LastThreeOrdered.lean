import Maths.SixSpeciesClassification.Hybrid.LastThreeAux

/-! All 1,254 prefix clauses. An absent prefix coordinate has a feasible
blocker containing the terminal prefix. The blocker need not be active,
so neither visibility nor positive mass is imposed on its face. -/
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

theorem all_map {α : Type} (xs : List α) (f : α → List Literal)
    (h : ∀ x ∈ xs, Sat v (f x)) : All v (xs.map f) := by
  intro c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  exact h x hx

theorem all_flat {α : Type} (xs : List α) (f : α → Clauses)
    (h : ∀ x ∈ xs, All v (f x)) : All v (xs.flatMap f) := by
  intro c hc
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hc
  exact h x hx c mem

theorem all_append {xs ys : Clauses} (x : All v xs) (y : All v ys) : All v (xs ++ ys) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (x c) (y c)

theorem all_one {c : List Literal} (h : Sat v c) : All v [c] := by
  intro d hd
  exact (List.mem_singleton.mp hd).symm ▸ h

variable (d : Layout)

def blockerRows (i : Species) (s : Mask) : Clauses :=
  let n := d.first + slot i s
  [[(pre i,false),((Atom.active s).code,false)],
   [(n,false),((Atom.physical s).code,true)],
   [(n,false),((flag s i true).code,false)]] ++
   ((List.finRange 6).filter fun j => !resident s j).map fun j => [(n,false),(pre j,false)]

def ordered : Clauses :=
  (List.finRange 6).flatMap fun i =>
    (absentMasks i).flatMap (blockerRows d i) ++
    [(pre i,true) :: (absentMasks i).map fun s => (d.first + slot i s,true)]

theorem blocker_sound (e : Evidence B r a w) (p : Primaries B r a w v)
    (aux : Aux d B r a w v) (i : Species) (s : Mask) (hs : s ∈ absentMasks i) :
    All v (blockerRows d i s) := by
  have absent := (absent_iff s i).mp hs
  have block := (aux.block i s hs).mp
  unfold blockerRows
  apply all_append
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    change Sat v c
    rcases hc with rfl|rfl|rfl
    · simp only [sat_cons,sat_nil,or_false,negative]
      by_cases yes : v (pre i)
      · exact Or.inr fun hit => absent ((e.strong.visible _ ((p.active s).mp hit)).2
          ((p.ordered i).mp yes))
      · exact Or.inl yes
    · simp only [sat_cons,sat_nil,or_false,negative,positive]
      exact or_iff_not_imp_left.mpr fun yes => (p.binds.physical s).mpr (block (not_not.mp yes)).1
    · simp only [sat_cons,sat_nil,or_false,negative]
      exact or_iff_not_imp_left.mpr fun yes hit =>
        (block (not_not.mp yes)).2.1.not_gt ((p.binds.pos s i absent).mp hit)
  · apply all_map
    intro j hj
    have out : j ∉ maskFace s.val := by
      have miss := (List.mem_filter.mp hj).2
      simp only [Bool.not_eq_true'] at miss
      simp [present_iff,miss]
    simp only [sat_cons,sat_nil,or_false,negative]
    exact or_iff_not_imp_left.mpr fun yes hit =>
      out ((block (not_not.mp yes)).2.2 ((p.ordered j).mp hit))

theorem ordered_sound (e : Evidence B r a w) (p : Primaries B r a w v)
    (aux : Aux d B r a w v) : All v (ordered d) := by
  apply all_flat
  intro i _
  apply all_append (all_flat _ _ (blocker_sound d e p aux i))
  apply all_one
  rw [sat_cons,positive]
  by_cases hi : i ∈ Hybrid.chosen B r
  · exact Or.inl ((p.ordered i).mpr hi)
  obtain ⟨S,sub,absent,ok,low⟩ := terminal_blocked (feasible B r) (rate B r) i hi
  obtain ⟨s,eq⟩ := ProfileAStateSupport.maskFace_surjective S
  rw [← eq] at sub absent ok low
  have mem := (absent_iff s i).mpr absent
  exact Or.inr ⟨(d.first + slot i s,true),List.mem_map.mpr ⟨s,mem,rfl⟩,
    (aux.block i s mem).mpr ⟨ok,low,sub⟩⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``all_map,``all_flat,``all_append,``all_one,``blocker_sound,``ordered_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
