import Maths.SixSpeciesClassification.Hybrid.LastThreeBlockA
import Maths.SixSpeciesClassification.Hybrid.LastThreeBlockB

/-! Both guarded clause blocks share all earlier variables. An anchor
may be physical without belonging to the weighted support. -/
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

open Coverage.Points (Key)

def rulesAB (p : Label) (first : Nat) : Clauses :=
  rulesA p first ++ rulesB p (first + 61)

theorem length_AB (p : Label) (first : Nat) : (rulesAB p first).length = 550 := by
  rw [rulesAB,List.length_append,rulesA_length,rulesB_length]

theorem extension (hp : Placed p) (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (h : Binds B r w v) (first : Nat) (large : 960 < first) :
    ∃ u, (∀ n < first, u n ↔ v n) ∧ All u (rulesAB p first) ∧ All u (quartet p) := by
  obtain ⟨a,keepA,early⟩ := extend p first lossesA v large
  have ha := h.of_agree (u := a) fun n hn => keepA n (by omega)
  obtain ⟨u,keepB,late⟩ := rulesB_sound hp row diag principal law ha (first+61) (by omega)
  have same : ∀ n < first, u n ↔ v n :=
    fun n hn => (keepB n (by omega)).trans (keepA n hn)
  have hu : Binds B r w u := h.of_agree fun n hn => same n (by omega)
  have before : Slots p first lossesA u := by
    apply early.of_agree large
    intro n hn
    rw [counts_a.2.2] at hn
    exact keepB n (by omega)
  refine ⟨u,same,?_,quartet_sound hp row diag principal hu⟩
  intro c hc
  exact (List.mem_append.mp hc).elim
    (rulesA_of_slots hp row diag principal law hu before c) (late c)

/-- No unknown implication about trajectories or refutation is part of this
definition. The input valuation must already have its specified physical,
chosen and rate flags. The extension preserves the whole preceding prefix. -/
def Sound (p : Label) (k : Key) (first : Nat) : Prop :=
  ∀ {B : Interaction} {r : State} {w : Face → ℝ} {v : Nat → Prop},
    (∀ i, B i i < 0) → WallOptional.Fits k B → PrincipalGrowth.PrincipalPositive 6 (-B) →
    WeightedFaces B r w → Binds B r w v →
    ∃ u, (∀ n < first, u n ↔ v n) ∧ All u (rulesAB p first) ∧ All u (quartet p)

theorem sound {k : Key} (hp : Placed p) (sig : layout p k = true)
    {first : Nat} (large : 960 < first) : Sound p k first := by
  intro B r w v diag fit pp law h
  exact extension hp (rows_of_fits sig fit) diag pp law h first large

theorem three_points :
    Sound label212 (0x5aac21810,0x480421000) 560496 ∧
    Sound label680 (0x4e91a8810,0x21100800) 575801 ∧
    Sound label682 (0x6a3918810,0x480900010) 574456 :=
  ⟨sound placements.1 layouts.1 (by decide),
   sound placements.2.1 layouts.2.1 (by decide),
   sound placements.2.2 layouts.2.2 (by decide)⟩

variable {k : Key} {first : Nat}

theorem compensated (ok : Sound p k first) (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits k B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (law : WallInput.Compensated B r) :
    ∃ w, WeightedFaces B r w ∧ (∑ S, w S = 1) ∧
      ∀ v, Binds B r w v → ∃ u, (∀ n < first, u n ↔ v n) ∧ All u (rulesAB p first) := by
  obtain ⟨w,h,mass,_⟩ := of_compensated law
  refine ⟨w,h,mass,?_⟩
  intro v hv
  obtain ⟨u,keep,all,_⟩ := ok diag fit principal h hv
  exact ⟨u,keep,all⟩

/-- On the proper-face alternative there are no chosen supports. -/
theorem no_chosen (ok : Sound p k first) (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits k B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (h : Binds B r (fun _ => 0) v) :
    ∃ u, (∀ n < first, u n ↔ v n) ∧ All u (rulesAB p first) := by
  have law : WeightedFaces B r (fun _ => 0) := by
    exact ⟨fun _ => le_rfl,fun _ hi => (lt_irrefl _ hi).elim,fun _ => by simp⟩
  obtain ⟨u,keep,all,_⟩ := ok diag fit principal law h
  exact ⟨u,keep,all⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``length_AB,``extension,``sound,``three_points,``compensated,``no_chosen] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
