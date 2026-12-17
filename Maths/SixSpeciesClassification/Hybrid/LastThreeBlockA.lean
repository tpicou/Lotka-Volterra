import Maths.SixSpeciesClassification.Hybrid.LastThreeTriggerA
import Maths.SixSpeciesClassification.Hybrid.LastThreeSlots

/-! The 256 triggers and 121 witness clauses of Rule A. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
open Maths.Counterexample
open WallDriven (Label f)
open ProfileAUVWMixtures (Mask resident)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable {p : Label} {B : Interaction} {r : State} {w : Face → ℝ} {v : Nat → Prop}

def premiseA (p : Label) (first : Nat) (W U S : Mask) : List Literal :=
  guarded p W ((physical p U,false) :: (sign p U 4 true,true) ::
    (sign p 0 5 true,true) :: (chosen p S,false) :: (sign p S 5 true,false) ::
    ((([0,4] : List Species).filter fun i => !resident S i).map
      (fun i => (sign p S i false,true)) ++ [(first,true)]))

def triggersA (p : Label) (first : Nat) : Clauses :=
  ([17,25] : List Mask).flatMap fun W =>
    comparisons.flatMap fun U => witnesses.map fun S => premiseA p first W U S

def rulesA (p : Label) (first : Nat) : Clauses :=
  triggersA p first ++ helpers p first lossesA

theorem rulesA_length (p : Label) (first : Nat) : (rulesA p first).length = 377 := by
  rw [rulesA,List.length_append,helpers_length,counts_a.2.2]
  simp [triggersA,comparisons,counts_a.2.1]

theorem rulesA_of_slots (hp : Placed p) (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (h : Binds B r w v) {first : Nat}
    (slots : Slots p first lossesA v) : All v (rulesA p first) := by
  intro c hc
  rcases List.mem_append.mp hc with ht | hh
  · obtain ⟨W,hw,hit⟩ := List.mem_flatMap.mp ht
    obtain ⟨U,hu,chosenS⟩ := List.mem_flatMap.mp hit
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp chosenS
    have hw' : W = 17 ∨ W = 25 := by simpa using hw
    apply guarded_sat
    intro guard
    simp only [sat_cons,negative,positive]
    by_cases phys : v (physical p U)
    · right
      by_cases fall : v (sign p U 4 true)
      · exact Or.inl fall
      right
      by_cases low : v (sign p 0 5 true)
      · exact Or.inl low
      right
      by_cases chosenS : v (chosen p S)
      · right
        by_cases rise : v (sign p S 5 true)
        · right
          by_contra no
          have weak : ∀ i ∈ ([0,4] : List Species), resident S i = false →
              ¬ v (sign p S i false) := by
            intro i hi absent bad
            exact no ⟨(sign p S i false,true),List.mem_append.mpr (.inl
              (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,by simp [absent]⟩,rfl⟩)),bad⟩
          have req := slots.req.mpr (trigger_a hp row diag principal law h hw' hu hs
            guard phys fall low chosenS rise weak)
          exact no ⟨(first,true),List.mem_append.mpr (.inr (by simp)),req⟩
        · exact Or.inl rise
      · exact Or.inl chosenS
    · exact Or.inl phys
  · exact helpers_sound slots _ hh

theorem rulesA_sound (hp : Placed p) (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (h : Binds B r w v) (first : Nat) (large : 960 < first) :
    ∃ u, (∀ n < first, u n ↔ v n) ∧ All u (rulesA p first) := by
  obtain ⟨u,same,slots⟩ := extend p first lossesA v large
  exact ⟨u,same,rulesA_of_slots hp row diag principal law
    (h.of_agree fun n hn => same n (by omega)) slots⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``rulesA_length,``rulesA_of_slots,``rulesA_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
