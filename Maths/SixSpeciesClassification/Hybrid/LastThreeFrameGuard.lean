import Maths.SixSpeciesClassification.Hybrid.LastThreeFrameSlots

/-! Translate the strict orientation of unit vectors to the selected guards. -/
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

open Masks.Core (all_append all_one all_map)
variable {p : Panel}

def emit (id : Nat) (pol : Bool) : List Literal :=
  if id = 0 then (if pol then [] else [(1,true),(1,false)])
  else if id = 1 then (if pol then [(1,true),(1,false)] else [])
  else [(id,pol)]

theorem emit_pos {id : Nat} (h : test v id) : Sat v (emit id true) := by
  unfold test at h
  unfold emit
  split_ifs at * <;> simp [sat_cons,sat_nil,positive,negative] at * <;> tauto

theorem emit_neg {id : Nat} (h : ¬ test v id) : Sat v (emit id false) := by
  unfold test at h
  unfold emit
  split_ifs at * <;> simp [sat_cons,sat_nil,positive,negative] at * <;> tauto

theorem sat_append (xs ys : List Literal) : Sat v (xs ++ ys) ↔ Sat v xs ∨ Sat v ys := by
  simp [Sat,or_and_right,exists_or]

def guardRows (p : Panel) : Clauses :=
  (axes p.cert).map (fun i => (p.guard i,false) :: emit (unit p.cert i) false) ++
  [[(p.rise,false),(p.pos,true)]] ++
  [(axes p.cert).map (fun i => (p.guard i,true)) ++ emit (rhs p.cert true) true ++
    [(p.pos,false),(p.allow,true)]]

theorem guard_sound (law : WeightedFaces B r w) (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (g : Signs B r p.cert v) (h : Slots B r w p v) : All v (guardRows p) := by
  refine all_append (all_append ?_ (all_one ?_)) (all_one ?_)
  · apply all_map
    intro i hi
    rw [sat_cons,negative]
    by_cases guard : v (p.guard i)
    · exact Or.inr (emit_neg fun hit =>
        (h.guard _ hi).mp guard ((g.basis _ ((axes_iff _ _).mp hi)).mp hit))
    exact Or.inl guard
  · simp only [sat_cons,sat_nil,or_false,positive,negative]
    by_cases rise : v p.rise
    · exact Or.inr (h.pos.mpr (Or.inl (h.rise.mp rise)))
    exact Or.inl rise
  · simp only [sat_append,sat_cons,sat_nil,or_false,positive,negative]
    by_cases onP : ∀ i ∈ p.f.P, 0 < E B r p.f i
    · by_cases neg : D B r p.f < 0
      · exact Or.inl (Or.inr (emit_pos (g.neg.mpr neg)))
      by_cases pos : v p.pos
      · exact Or.inr (Or.inr (h.allow.mpr (Dynamic.forces law pp g.omitted onP
          (not_lt.mp neg) (h.pos.mp pos))))
      exact Or.inr (Or.inl pos)
    obtain ⟨i,bad⟩ := not_forall.mp onP
    obtain ⟨axis,fail⟩ := not_imp.mp bad
    have mem := (axes_iff p.cert i).mpr axis
    exact Or.inl (Or.inl ⟨(p.guard i,true),List.mem_map.mpr ⟨i,mem,rfl⟩,
      (h.guard i mem).mpr fail⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``emit_pos,``emit_neg,``sat_append,``guard_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Signed
