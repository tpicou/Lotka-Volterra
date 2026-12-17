import Maths.SixSpeciesClassification.Hybrid.LastThreeNumeric

/-! Glue the guarded extension to a checked refutation of the full retained
formula. The earlier inputs must hold under *one* valuation that interprets
the primaries on the very same weighted law used by both guarded rules. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
open Maths.Counterexample
open Coverage.Points (Key)
open AveragedFamilyClauses (holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

variable {k : Key} {first : Nat} {raw early late cs : Clauses}

theorem bounded_of_all (h : (cs.all fun c => c.all fun l => decide (l.1 < first)) = true) :
    ∀ c ∈ cs, ∀ l ∈ c, l.1 < first := by
  intro c hc l hl
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c hc) l hl)

theorem preserve {u v : Nat → Prop} (same : ∀ n < first, u n ↔ v n)
    (bounded : ∀ c ∈ cs, ∀ l ∈ c, l.1 < first) (sat : All v cs) : All u cs := by
  intro c hc
  obtain ⟨⟨i,b⟩,hl,ok⟩ := sat c hc
  have eq := same i (bounded c hc _ hl)
  refine ⟨(i,b),hl,?_⟩
  cases b
  · exact fun hit => ok (eq.mp hit)
  · exact eq.mpr ok

def Failed (B : Interaction) (r : State) : Prop :=
  ¬ WallFacet.ProperAcyclic B r (WallPortfolio.visible B r) ∨ WallInput.Compensated B r

/-- The only Boolean satisfaction premise is the *earlier* clause block.
Physicality at every mask, the weights and every absent-species rate are
tied to the same matrix and intrinsic growth rates. -/
def Models (k : Key) (early : Clauses) : Prop :=
  ∀ (B : Interaction) (r : State), (∀ i, B i i < 0) → WallOptional.Fits k B →
    PrincipalGrowth.PrincipalPositive 6 (-B) →
    (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
    Failed B r →
    ∃ (w : Face → ℝ) (v : Nat → Prop), WeightedFaces B r w ∧ Binds B r w v ∧ All v early

theorem excludes (ok : Numeric.Retained k first late)
    (impossible : ∀ v, ¬ All v raw) (suffix_eq : raw = early ++ late)
    (bounded : ∀ c ∈ early, ∀ l ∈ c, l.1 < first) (models : Models k early) :
    WallInput.Required k := by
  intro B r diag fit principal eq
  have no (bad : Failed B r) : False := by
    obtain ⟨w,v,law,binding,sat⟩ := models B r diag fit principal eq bad
    obtain ⟨u,keep,last⟩ := ok diag fit principal law binding
    have initial := preserve keep bounded sat
    apply impossible u
    rw [suffix_eq]
    intro c hc
    exact (List.mem_append.mp hc).elim (initial c) (last c)
  exact ⟨Classical.byContradiction fun cyc => no (.inl cyc),fun comp => no (.inr comp)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``bounded_of_all,``preserve,``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
