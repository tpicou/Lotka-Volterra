import Maths.SixSpeciesClassification.Hybrid.DriverLine
import Maths.SixSpeciesClassification.Hybrid.LastThreeGlue

/-! The driver and line rules read the same valuation. Their fresh variables
are consecutive, and both extensions preserve all earlier arithmetic,
graph and dynamical clauses. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Driver
open Maths.Counterexample
open WallDriven (Label f)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWClauses (faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option Elab.async false
variable {p : Label} {B : Interaction} {r : State} {w : Face → ℝ} {v : Nat → Prop}
  {first : Nat}

def line (p : Label) (first : Nat) : Clauses :=
  (witnesses p).flatMap (probes p first) ++
  ((List.finRange (outside p).length).flatMap (fun j =>
    [[(first + 3 + 1 + j.val,false),(chosen p ((outside p).get j).1,true)],
     [(first + 3 + 1 + j.val,false),(sign p ((outside p).get j).1 ((outside p).get j).2 false,true)]]) ++
   [[(first,false),(first+1,false),(first+2,false),(first+3,false)] ++
     (List.finRange (outside p).length).map fun j => (first+3+1+j.val,true)])

theorem line_sound (hp : Placed p) (hcpl : Complete p) (h : Binds B r w v) (rows : WallDriven.Rows p B)
    (diag : ∀ i, B i i < 0) (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (sl : LineSlots p B r w first v) :
    All v (line p first) := by
  intro c hc
  change Sat v c
  rcases List.mem_append.mp hc with probe | rest
  · obtain ⟨s,hs,hc'⟩ := List.mem_flatMap.mp probe
    exact probes_sound hp h sl hs c hc'
  rcases List.mem_append.mp rest with guard | last
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp guard
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    by_cases hit : v (first + 3 + 1 + j.val)
    · have loss := (sl.bad j).mp hit
      rcases hj with rfl | rfl
      · exact (sat_cons _ _).mpr (Or.inr ((sat_cons _ _).mpr (Or.inl loss.1)))
      · exact (sat_cons _ _).mpr (Or.inr ((sat_cons _ _).mpr (Or.inl loss.2)))
    · rcases hj with rfl | rfl <;> exact (sat_cons _ _).mpr (Or.inl hit)
  · obtain rfl := List.mem_singleton.mp last
    simp only [List.cons_append,List.nil_append,sat_cons,negative]
    by_cases a : v first
    · by_cases b : v (first+1)
      · by_cases c : v (first+2)
        · by_cases d : v (first+3)
          · obtain ⟨z,hz,hit⟩ := line_loss hp hcpl h rows diag pp law sl a b c d
            obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(first+3+1+j.val,true),
              List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,(sl.bad j).mpr hit⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
        · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inl b)
    · exact Or.inl a

def both (p : Label) (first : Nat) : Clauses :=
  driven p first ++ line p (first+61)

theorem retained {k : Coverage.Points.Key} {cs : Clauses}
    (hp : Placed p) (hcpl : Complete p) (layout : WallDriven.layout p k = true)
    (large : 960 < first) (matchRows : Core.sub (both p first) cs = true) :
    Numeric.Retained k first cs := by
  intro B r w v diag fit pp law h
  have rows := WallDriven.rows_of_fits layout fit
  obtain ⟨a,keep,slots⟩ := extend p first targets v large
  obtain ⟨u,keep',flags⟩ := extendLine p B r w (first+61) a (by omega)
  have same : ∀ n < first, u n ↔ v n := fun n hn => (keep' n (by omega)).trans (keep n hn)
  have low : Binds B r w u := h.of_agree (fun n hn => same n (by omega))
  have before : Slots p first targets u := by
    apply slots.of_agree large
    intro n hn
    rw [target_count] at hn
    exact keep' n (by omega)
  refine ⟨u,same,Core.sub_sound matchRows ?_⟩
  intro c hc
  exact (List.mem_append.mp hc).elim (driven_sound hp low rows diag pp law before c)
    (line_sound hp hcpl low rows diag pp law flags c)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``line_sound, ``retained] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Driver
