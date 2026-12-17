import Maths.SixSpeciesClassification.Hybrid.LastThreeSlots

/-! All 173 Rule B clauses in their emitted order. The first request is
for local mask 17, followed by 32 loss slots. The second request for 25
is followed by 40 loss slots. Only fresh variables are assigned. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
open Maths.Counterexample
open WallDriven (Label)
open ProfileAUVWMixtures (Mask)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def blockB (p : Label) (first : Nat) (W : Mask) : Clauses :=
  (triggersB W).map (fun S => guarded p W
    [(sign p 0 5 true,true),(chosen p S,false),(first,true)]) ++
    helpers p first (lossesB W)

def rulesB (p : Label) (first : Nat) : Clauses :=
  blockB p first 17 ++ blockB p (first + 33) 25

theorem blockB_lengths (p : Label) (first : Nat) :
    (blockB p first 17).length = 80 ∧ (blockB p first 25).length = 93 := by
  obtain ⟨a,b,c,d⟩ := counts
  simp only [blockB,List.length_append,List.length_map,helpers_length,a,b,c,d]
  decide +kernel

theorem rulesB_length (p : Label) (first : Nat) : (rulesB p first).length = 173 := by
  rw [rulesB,List.length_append,(blockB_lengths p first).1,(blockB_lengths p (first + 33)).2]

variable {p : Label} {B : Interaction} {r : State} {w : Face → ℝ} {v : Nat → Prop}

theorem blockB_sound (hp : Placed p) (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (h : Binds B r w v) {first : Nat}
    {W : Mask} (hw : W = 17 ∨ W = 25) (slots : Slots p first (lossesB W) v) :
    All v (blockB p first W) := by
  intro c hc
  rcases List.mem_append.mp hc with trigger | help
  · obtain ⟨S,hs,rfl⟩ := List.mem_map.mp trigger
    apply guarded_sat
    intro ok
    simp only [sat_cons,positive,negative,sat_nil,or_false]
    by_cases high : v (sign p 0 5 true)
    · exact Or.inl high
    by_cases hit : v (chosen p S)
    · exact Or.inr (Or.inr (slots.req.mpr (trigger_b hp row diag principal law h hw hs ok high hit)))
    · exact Or.inr (Or.inl hit)
  · exact helpers_sound slots c help

/-- Keep all earlier literals, including those of Rule A when present.
The two anchors have distinct requests and disjoint witness intervals. -/
theorem rulesB_sound (hp : Placed p) (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (h : Binds B r w v) (first : Nat) (large : 960 < first) :
    ∃ u, (∀ n < first, u n ↔ v n) ∧ All u (rulesB p first) := by
  obtain ⟨a,keepA,early⟩ := extend p first (lossesB 17) v large
  obtain ⟨u,keepB,late⟩ := extend p (first + 33) (lossesB 25) a (by omega)
  have same : ∀ n < first, u n ↔ v n :=
    fun n hn => (keepB n (by omega)).trans (keepA n hn)
  have low : Binds B r w u := h.of_agree fun n hn => same n (lt_of_le_of_lt hn large)
  have before : Slots p first (lossesB 17) u := by
    apply early.of_agree large
    intro n hn
    rw [counts.2.2.1] at hn
    exact keepB n (by omega)
  refine ⟨u,same,?_⟩
  intro c hc
  exact (List.mem_append.mp hc).elim
    (blockB_sound hp row diag principal law low (Or.inl rfl) before c)
    (blockB_sound hp row diag principal law low (Or.inr rfl) late c)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``blockB_lengths,``rulesB_length,``blockB_sound,``rulesB_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
