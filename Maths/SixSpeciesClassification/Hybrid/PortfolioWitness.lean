import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! The active vertices are all vertices on nonempty directed loops in a
specified visible graph. In the saturated case this includes any intermediate
vertices of the return paths, regardless of their weight in the mixture. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioPredecessor

open Maths.Counterexample Relation
open Trace414

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def StrictStep (B : Interaction) (r : State) (a : Face → Prop) (S T : Face) : Prop :=
  a S ∧ a T ∧ S ≠ T ∧
  (∀ i, i ∈ T → i ∉ S → 0 < rate B r S i) ∧
  (∀ i, i ∈ S → i ∉ T → rate B r T i ≤ 0)

theorem StrictStep.weak {B : Interaction} {r : State} {a : Face → Prop} {S T : Face}
    (h : StrictStep B r a S T) : WeakReal.Step B r a S T :=
  ⟨h.1,h.2.1,h.2.2.1,fun i ht hs => (h.2.2.2.1 i ht hs).le,h.2.2.2.2⟩

structure Witness (B : Interaction) (r : State) (a : Face → Prop) : Prop where
  live : ∃ S, a S
  proper : ∀ S, a S → S ≠ Finset.univ
  physical : ∀ S, a S → feasible B r S
  visible : ∀ S, a S → WallPortfolio.visible B r S
  forward : ∀ S, a S → ∃ T, StrictStep B r a S T
  backward : ∀ S, a S → ∃ T, StrictStep B r a T S

variable {B : Interaction} {r : State} {a : Face → Prop}

theorem Witness.family (h : Witness B r a) : WeakReal.Family B r a := by
  refine ⟨h.live,h.proper,h.physical,fun S hs => (h.visible S hs).1,?_⟩
  intro S hs
  obtain ⟨T,e⟩ := h.forward S hs
  exact ⟨T,e.weak⟩

theorem Witness.gains (h : Witness B r a)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) {S T : Face}
    (e : StrictStep B r a S T) : ∃ i, i ∈ T ∧ i ∉ S := by
  refine edge_gains (feasible B r) (rate B r) (subface_invader_of_principal B r principal) ?_
  exact ⟨e.2.2.1,h.physical _ e.1,h.physical _ e.2.1,h.proper _ e.1,h.proper _ e.2.1,
    e.2.2.2.1,e.2.2.2.2⟩

private def loops (B : Interaction) (r : State) (good : Face → Prop) (S : Face) : Prop :=
  TransGen (Edge (fun T => feasible B r T ∧ good T) (rate B r)) S S

private theorem loop_vertex {good : Face → Prop} {S : Face} (h : loops B r good S) :
    feasible B r S ∧ good S ∧ S ≠ Finset.univ := by
  obtain ⟨_,e,_⟩ := TransGen.head'_iff.mp h
  exact ⟨e.2.1.1,e.2.1.2,e.2.2.2.1⟩

private theorem loop_witness {good : Face → Prop}
    (vis : ∀ S, good S → WallPortfolio.visible B r S) (live : ∃ S, loops B r good S) :
    Witness B r (loops B r good) := by
  refine ⟨live,fun _ h => (loop_vertex h).2.2,fun _ h => (loop_vertex h).1,
    fun S h => vis S (loop_vertex h).2.1,?_,?_⟩
  · intro S hs
    obtain ⟨T,e,path⟩ := TransGen.head'_iff.mp hs
    have ht : loops B r good T := TransGen.tail'_iff.mpr ⟨S,path,e⟩
    exact ⟨T,hs,ht,e.1,e.2.2.2.2.2.1,e.2.2.2.2.2.2⟩
  · intro S hs
    obtain ⟨T,path,e⟩ := TransGen.tail'_iff.mp hs
    have ht : loops B r good T := TransGen.head'_iff.mpr ⟨S,e,path⟩
    exact ⟨T,ht,hs,e.1,e.2.2.2.2.2.1,e.2.2.2.2.2.2⟩

/-- A proper-face cycle supplies a witness missing one common species. -/
theorem of_cycle {k : Species}
    (cyc : Cycle (fun S => feasible B r S ∧ (WallPortfolio.visible B r S ∧
      WallFacet.missing k S)) (rate B r) ∅) :
    ∃ a, Witness B r a ∧ ∀ S, a S → k ∉ S := by
  let good := fun S => WallPortfolio.visible B r S ∧ WallFacet.missing k S
  let pred := fun S => feasible B r S ∧ good S
  have strip {S T : Face} (path : TransGen (Restricted pred (rate B r) ∅) S T) :
      TransGen (Edge pred (rate B r)) S T := by
    induction path with
    | single e => exact .single e.2.2
    | tail _ e ih => exact ih.tail e.2.2
  obtain ⟨S,path⟩ := cyc
  have live : ∃ T, loops B r good T := ⟨S,strip path⟩
  exact ⟨_,loop_witness (fun _ h => h.1) live,fun _ h => (loop_vertex h).2.1.2⟩

private theorem round_trip {R : Face → Face → Prop} {S T : Face} (ne : S ≠ T)
    (f : ReflTransGen R S T) (b : ReflTransGen R T S) : TransGen R S S := by
  have positive : TransGen R S T := by
    cases f with
    | refl => exact (ne rfl).elim
    | tail path e => exact TransGen.tail'_iff.mpr ⟨_,path,e⟩
  obtain ⟨U,e,rest⟩ := TransGen.head'_iff.mp positive
  exact TransGen.head'_iff.mpr ⟨U,e,rest.trans b⟩

/-- Distinct occupied faces rule out a singleton component even though
the path relation used in Compensated is reflexive. All occupied faces
are active, while activity does not require positive mass. -/
theorem of_compensated (h : WallInput.Compensated B r) :
    ∃ (a : Face → Prop) (w : Face → ℝ), Witness B r a ∧
      (∀ S, 0 ≤ w S) ∧ (∑ S, w S = 1) ∧ (∀ S, 0 < w S → a S) ∧
      ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  obtain ⟨w,base,other,nn,total,hb,ho,ne,eligible,mean,_⟩ := h
  let good := WallPortfolio.visible B r
  have baseLoop : loops B r good base :=
    round_trip ne (eligible other ho).2.2.2.1 (eligible other ho).2.2.2.2
  have live : ∃ T, loops B r good T := ⟨base,baseLoop⟩
  refine ⟨loops B r good,w,loop_witness (fun _ h => h) live,nn,total,?_,mean⟩
  intro S hs
  by_cases eq : S = base
  · exact eq.symm ▸ baseLoop
  · exact round_trip eq (eligible S hs).2.2.2.2 (eligible S hs).2.2.2.1

open Lean Elab Command in
run_cmd do
  for decl in #[``Witness.family,``Witness.gains,``of_cycle,``of_compensated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioPredecessor
