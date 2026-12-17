import Maths.SixSpeciesClassification.Hybrid.MinorExpansion
import Maths.SixSpeciesClassification.Hybrid.WallOptional

/-! Direct sign checker for an ordered minor of [I | -B | r]. All
off-diagonal entries allowed by the template may vanish independently.
Only the diagonal is strictly fixed. The recursion stops after a given
number of column expansions. Running out of steps yields no information
unless a repeated column or a permutation of the identity is detected. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorCheck
open Maths.Counterexample
open Coverage.Points (Key)
open CondensedFacetRules (pattern)
open MinorSigns (Columns Choices value source unitCode flip)
open MinorSigns.Choices
noncomputable section

def coeff (key : Key) (i j : Species) : Choices :=
  let s := pattern key.1 key.2 i j
  if i = j then onlyPos
  else if s = 0 then onlyZero
  else if s = 1 then maybeNeg
  else if s = 2 then maybePos
  else any

def entry12 (key : Key) (i : Species) (l : Fin 12) : Choices :=
  if hl : l.val < 6 then
    if i = (⟨l.val,hl⟩ : Species) then onlyPos else onlyZero
  else coeff key i ⟨l.val - 6,by omega⟩

def entry (key : Key) (i : Species) (l : Fin 13) : Choices :=
  Fin.lastCases any (entry12 key i) l

theorem coeff_holds {key : Key} {B : Interaction}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B) (i j : Species) :
    (coeff key i j).Holds (-B i j) := by
  dsimp only [coeff]
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl,pos_iff]
    exact neg_pos.mpr (diag i)
  rw [ite_eq_right eq]
  split_ifs with h0 h1 h2
  · apply (zero_iff _).mpr
    exact neg_eq_zero.mpr ((fit i j).elim id (fun h => h.1 h0))
  · rw [nonpos_iff,neg_nonpos]
    exact (fit i j).elim (fun h => h.ge) (fun h => (h.2.1 h1).le)
  · rw [nonneg_iff,neg_nonneg]
    exact (fit i j).elim (fun h => h.le) (fun h => (h.2.2 h2).le)
  · exact any_holds _

theorem entry_holds {key : Key} {B : Interaction}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (i : Species) (l : Fin 13) :
    (entry key i l).Holds (source B r l i) := by
  refine Fin.lastCases ?_ (fun j => ?_) l
  · rw [entry,Fin.lastCases_last]
    exact any_holds _
  · rw [entry,Fin.lastCases_castSucc,source,Fin.lastCases_castSucc,entry12,MinorFaces.source]
    by_cases hj : j.val < 6
    · rw [dite_eq_left hj,dite_eq_left hj]
      have h := unit_entry B r i ⟨j.val,hj⟩
      rwa [MinorSigns.source_unit] at h
    · rw [dite_eq_right hj,dite_eq_right hj]
      exact coeff_holds diag fit i ⟨j.val - 6,by omega⟩

def distinct (c : Columns) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    decide (c i = c j → i = j)

theorem distinct_iff (c : Columns) : distinct c = true ↔ Function.Injective c := by
  simp only [distinct,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  rfl

def units (c : Columns) : Bool :=
  (List.finRange 6).all fun i => decide ((c i).val < 6)

def seed (c : Columns) : Choices :=
  if units c then if flip c then onlyNeg else onlyPos else any

theorem seed_holds (B : Interaction) (r : State) (c : Columns) (inj : Function.Injective c) :
    (seed c).Holds (value B r c) := by
  rw [seed]
  by_cases u : units c = true
  · rw [ite_eq_left u]
    simp only [units,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq] at u
    let p (i : Species) : Species := ⟨(c i).val,u i⟩
    have arrange (i : Species) : c i = unitCode (p i) := Fin.ext rfl
    have one : Function.Injective p := by
      intro i j eq
      apply inj
      rw [arrange i,arrange j,eq]
    have order : Monotone unitCode := by intro i j h; exact h
    exact sorted_holds B r c unitCode p one arrange order (units_holds B r)
  · rw [ite_eq_right u]
    exact any_holds _

def pivot (c : Columns) : Option Species :=
  (List.finRange 6).find? fun i => decide (6 ≤ (c i).val)

def estimate (key : Key) : ℕ → Columns → Choices
  | 0, c => if distinct c then seed c else onlyZero
  | n+1, c =>
    if distinct c then
      match pivot c with
      | none => seed c
      | some k =>
        step (fun i =>
          if entry key i (c k) = onlyZero then any
          else estimate key n (Function.update c k (unitCode i)))
          (fun i => entry key i (c k))
    else onlyZero

theorem estimate_holds {key : Key} {B : Interaction}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (n : ℕ) (c : Columns) :
    (estimate key n c).Holds (value B r c) := by
  have duplicate (d : Columns) (bad : ¬ distinct d = true) :
      onlyZero.Holds (value B r d) :=
    (zero_iff _).mpr (MinorSigns.repeated_of_not_injective B r d
      (fun inj => bad ((distinct_iff d).mpr inj)))
  induction n generalizing c with
  | zero =>
    rw [estimate]
    by_cases ok : distinct c = true
    · rw [ite_eq_left ok]
      exact seed_holds B r c ((distinct_iff _).mp ok)
    · rw [ite_eq_right ok]
      exact duplicate c ok
  | succ n ih =>
    rw [estimate]
    by_cases ok : distinct c = true
    · rw [ite_eq_left ok]
      cases pivot c with
      | none => exact seed_holds B r c ((distinct_iff _).mp ok)
      | some k =>
        refine step_holds B r c k _ _ ?_ (fun i => entry_holds diag fit r i (c k))
        intro i
        split
        · exact any_holds _
        · exact ih _
    · rw [ite_eq_right ok]
      exact duplicate c ok

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``coeff_holds, ``entry_holds, ``distinct_iff, ``seed_holds, ``estimate_holds] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorCheck
