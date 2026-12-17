import Maths.SixSpeciesClassification.Hybrid.LastThreeMasks

/-! The exact comparison class, the outside-loss search and the optional
quartet clauses. The empty support is omitted from the Rule B triggers
as in the Boolean query. Growth flags on residents are never required. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
open Maths.Counterexample
open WallDriven (Label f)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWClauses (faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable {p : Label} {B : Interaction} {r : State} {w : Face → ℝ} {v : Nat → Prop}

def insideB (W S : Mask) : Bool :=
  !resident S 0 && !resident S 5 && (resident S 1 || resident S 3 || W == 17)

theorem inside_iff (hp : Placed p) {W : Mask} (hw : W = 17 ∨ W = 25) (S : Mask) :
    insideB W S = true ↔ ClassB p (face p W) (face p S) := by
  rcases hw with rfl | rfl
  · have h := (miss hp 17 3).mpr (by decide)
    simp [insideB,ClassB,h,mem_face hp]
  · have h := (mem_face hp 25 3).mpr (by decide)
    simp [insideB,ClassB,h,mem_face hp,and_assoc]

def triggersB (W : Mask) : List Mask :=
  faces.filter fun s => s != 0 && insideB W s

/-- Candidate pairs in the order used to allocate the auxiliary literals.
They include every strictly negative missing-species witness outside
the specified class. -/
def candidates (inside : Mask → Bool) (axes : List Species) : List (Mask × Species) :=
  (faces.filter fun t => !inside t).flatMap fun t =>
    (axes.filter fun i => !resident t i).map fun i => (t,i)

def lossesB (W : Mask) := candidates (insideB W) [0,5]

theorem counts :
    triggersB 17 = [2,4,6,8,10,12,14,16,18,20,22,24,26,28,30] ∧
    triggersB 25 = [2,6,8,10,12,14,18,22,24,26,28,30] ∧
    (lossesB 17).length = 32 ∧ (lossesB 25).length = 40 := by decide +kernel

def Loss (p : Label) (v : Nat → Prop) (z : Mask × Species) : Prop :=
  v (chosen p z.1) ∧ v (sign p z.1 z.2 false)

theorem loss_of_negative (hp : Placed p) (h : Binds B r w v)
    {inside : Mask → Bool} {axes : List Species} {t : Mask} {i : Species}
    (out : inside t = false) (axis : i ∈ axes) (mass : 0 < w (face p t))
    (bad : p i ∉ face p t ∧ f p B r (face p t) i < 0) :
    ∃ z ∈ candidates inside axes, Loss p v z := by
  have absent := (miss hp t i).mp bad.1
  have masks : ∀ (s : Mask) (j : Species), resident s j = false → s.val < 63 := by decide +kernel
  have proper := masks t i absent
  refine ⟨(t,i),?_,(h.chosen _).mpr mass,(h.neg _ _ bad.1).mpr bad.2⟩
  refine List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr
    ⟨ProfileAUVWInterpretation.mem_faces.mpr proper,by simp [out]⟩,?_⟩
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨axis,by simp [absent]⟩,rfl⟩

/-- A true trigger forces an actual strict negative witness in one of
the specific Boolean slots. Zero growth cannot fill such a slot. -/
theorem trigger_b (hp : Placed p) (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (h : Binds B r w v) {W S : Mask}
    (hw : W = 17 ∨ W = 25) (hs : S ∈ triggersB W)
    (ok : Guard p v W) (low : ¬ v (sign p 0 5 true)) (hit : v (chosen p S)) :
    ∃ z ∈ lossesB W, Loss p v z := by
  have within := (inside_iff hp hw S).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hs).2).2
  obtain ⟨T,mass,out,bad⟩ := rule_b row diag principal law ((guard_iff hp h hw).mp ok)
    ((intrinsic_iff hp row h).mp low) (face p S) ((h.chosen _).mp hit) within
  obtain ⟨t,rfl⟩ := onto hp T
  have no : insideB W t = false := Bool.eq_false_iff.mpr fun ht => out ((inside_iff hp hw t).mp ht)
  rcases bad with h0 | h5
  · exact loss_of_negative hp h no (axes := [0,5]) (i := 0) (by decide) mass h0
  · exact loss_of_negative hp h no (axes := [0,5]) (i := 5) (by decide) mass h5

def quartet (p : Label) : Clauses :=
  ([8,24,40,56] : List Mask).map (fun s =>
    [(physical p 25,false),(physical p s,false),(sign p s 0 true,true)]) ++
  [[(physical p 17,false),(physical p 25,false),(sign p 17 5 true,false),(sign p 25 5 true,true)],
   [(physical p 17,false),(physical p 25,false),(sign p 17 5 false,true),(sign p 25 5 false,false)]]

def Sat (v : Nat → Prop) (c : List Literal) : Prop := ∃ l ∈ c, holds v l

theorem sat_cons (l : Literal) (c : List Literal) : Sat v (l :: c) ↔ holds v l ∨ Sat v c := by
  simp [Sat]

theorem sat_nil : ¬ Sat v [] := by simp [Sat]

theorem positive (n : Nat) : holds v (n,true) ↔ v n := Iff.rfl

theorem negative (n : Nat) : holds v (n,false) ↔ ¬ v n := Iff.rfl

/-- All six optional clauses are true on the same valuation. No anchor
growth or weight is required for these clauses. -/
theorem quartet_sound (hp : Placed p) (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (h : Binds B r w v) :
    All v (quartet p) := by
  intro c hc
  change Sat v c
  rcases List.mem_append.mp hc with first | last
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp first
    simp only [sat_cons,sat_nil,positive,negative,or_false]
    by_cases hw : v (physical p 25)
    · by_cases fs : v (physical p s)
      · have bits : ∀ t ∈ ([8,24,40,56] : List Mask),
            resident t 0 = false ∧ resident t 1 = false ∧ resident t 2 = false ∧
            resident t 3 = true := by decide
        obtain ⟨a,b,d,e⟩ := bits s hs
        have s0 := (miss hp s 0).mpr a
        exact Or.inr (Or.inr ((h.pos _ _ s0).mpr
          (q2 row diag principal (pivot hp h (Or.inr rfl) hw) ((mem_face hp 25 3).mpr (by decide))
            _ ((h.physical _).mp fs) s0 ((miss hp s 1).mpr b) ((miss hp s 2).mpr d)
            ((mem_face hp s 3).mpr e))))
      · exact Or.inr (Or.inl fs)
    · exact Or.inl hw
  have ordered (hu : v (physical p 17)) (hw : v (physical p 25)) :
      f p B r (face p 17) 5 ≤ f p B r (face p 25) 5 :=
    q3 row diag principal (pivot hp h (Or.inr rfl) hw) (pivot hp h (Or.inl rfl) hu)
      ((miss hp 17 3).mpr (by decide))
  have u5 := (miss hp 17 5).mpr (by decide)
  have w5 := (miss hp 25 5).mpr (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at last
  by_cases hu : v (physical p 17)
  · by_cases hw : v (physical p 25)
    · rcases last with rfl | rfl <;> simp only [sat_cons,sat_nil,positive,negative,or_false]
      · refine Or.inr (Or.inr ?_)
        by_cases pos : v (sign p 17 5 true)
        · exact Or.inr ((h.pos _ _ w5).mpr
            (lt_of_lt_of_le ((h.pos _ _ u5).mp pos) (ordered hu hw)))
        · exact Or.inl pos
      · refine Or.inr (Or.inr ?_)
        by_cases neg : v (sign p 25 5 false)
        · exact Or.inl ((h.neg _ _ u5).mpr
            (lt_of_le_of_lt (ordered hu hw) ((h.neg _ _ w5).mp neg)))
        · exact Or.inr neg
    · rcases last with rfl | rfl <;> simp [sat_cons,negative,hw]
  · rcases last with rfl | rfl <;> simp [sat_cons,negative,hu]

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``inside_iff,``counts,``loss_of_negative,``trigger_b,``quartet,``quartet_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
