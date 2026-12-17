import Maths.SixSpeciesClassification.Hybrid.LastThreeCore
import Maths.SixSpeciesClassification.Hybrid.PortfolioPredecessor

/-! Use only the component of a chosen root. Keeping every loop vertex
of the graph would not, by itself, justify the connectivity clauses.
Here the active vertices are mutually reachable by actual strict edges.
Intermediate vertices need not have positive weight. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
open Maths.Counterexample Relation
open PortfolioPredecessor (StrictStep Witness)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ}

def component (R : Face → Face → Prop) (b S : Face) : Prop :=
  ReflTransGen R b S ∧ ReflTransGen R S b

structure Strong (B : Interaction) (r : State) (a : Face → Prop) : Prop
    extends Witness B r a where
  paths : ∀ S, a S → ∀ T, a T → ReflTransGen (StrictStep B r a) S T

private theorem raised {R : Face → Face → Prop} {b S T : Face}
    (h : ReflTransGen R S T) (hs : component R b S) (ht : component R b T)
    (lift : ∀ s t, component R b s → component R b t → R s t →
      StrictStep B r (component R b) s t) :
    ReflTransGen (StrictStep B r (component R b)) S T := by
  induction h with
  | refl => exact .refl
  | tail path edge ih =>
    have middle : component R b _ := ⟨hs.1.trans path, ht.2.head edge⟩
    exact (ih middle).tail (lift _ _ middle ht edge)

private theorem positive_loop {R : Face → Face → Prop} {b S : Face}
    (loop : TransGen R b b) (hs : component R b S) : TransGen R S S := by
  by_cases e : b = S
  · subst S
    exact loop
  have path : TransGen R b S := by
    cases hs.1 with
    | refl => exact (e rfl).elim
    | tail p t => exact TransGen.tail'_iff.mpr ⟨_,p,t⟩
  obtain ⟨U,tail,edge⟩ := TransGen.tail'_iff.mp path
  exact TransGen.tail'_iff.mpr ⟨U,hs.2.trans tail,edge⟩

private theorem rooted {good : Face → Prop} {b : Face}
    (vis : ∀ S, good S → WallPortfolio.visible B r S)
    (loop : TransGen (Edge (fun S => feasible B r S ∧ good S) (rate B r)) b b) :
    Strong B r (component (Edge (fun S => feasible B r S ∧ good S) (rate B r)) b) ∧
      ∀ S, component (Edge (fun S => feasible B r S ∧ good S) (rate B r)) b S → good S := by
  let R := Edge (fun S => feasible B r S ∧ good S) (rate B r)
  let A := component R b
  have member (S : Face) (h : A S) : feasible B r S ∧ good S ∧ S ≠ Finset.univ := by
    obtain ⟨_,e,_⟩ := TransGen.head'_iff.mp (positive_loop loop h)
    exact ⟨e.2.1.1,e.2.1.2,e.2.2.2.1⟩
  have lift (S T : Face) (hs : A S) (ht : A T) (e : R S T) : StrictStep B r A S T :=
    ⟨hs,ht,e.1,e.2.2.2.2.2.1,e.2.2.2.2.2.2⟩
  refine ⟨⟨⟨⟨b,.refl,.refl⟩,fun S h => (member S h).2.2,fun S h => (member S h).1,
    fun S h => vis S (member S h).2.1,?_,?_⟩,?_⟩,fun S h => (member S h).2.1⟩
  · intro S hs
    obtain ⟨T,e,p⟩ := TransGen.head'_iff.mp (positive_loop loop hs)
    exact ⟨T,lift S T hs ⟨hs.1.tail e,p.trans hs.2⟩ e⟩
  · intro S hs
    obtain ⟨T,p,e⟩ := TransGen.tail'_iff.mp (positive_loop loop hs)
    exact ⟨T,lift T S ⟨hs.1.trans p,hs.2.head e⟩ hs e⟩
  · intro S hs T ht
    exact raised (hs.2.trans ht.1) hs ht lift

/-- A proper face has a single common missing coordinate and all weights
zero. The other branch has unit total mass and permits zero-mass vertices. -/
structure Evidence (B : Interaction) (r : State) (a : Face → Prop) (w : Face → ℝ) : Prop where
  strong : Strong B r a
  law : WeightedFaces B r w
  occupied : ∀ S, 0 < w S → a S
  branch : (w = (fun _ => 0) ∧ ∃ i : Species, ∀ S, a S → i ∉ S) ∨ (∑ S, w S = 1)

theorem witness (bad : Failed B r) : ∃ a w, Evidence B r a w := by
  rcases bad with cyc | comp
  · unfold WallFacet.ProperAcyclic WallCore.Acyclic at cyc
    obtain ⟨k,denied⟩ := not_forall.mp cyc
    obtain ⟨b,path⟩ := not_not.mp denied
    let good := fun S => WallPortfolio.visible B r S ∧ WallFacet.missing k S
    let R := Edge (fun S => feasible B r S ∧ good S) (rate B r)
    have loop : TransGen R b b := by
      have strip {S T : Face} (h : TransGen (Restricted (fun F => feasible B r F ∧ good F)
          (rate B r) ∅) S T) : TransGen R S T := by
        induction h with
        | single e => exact .single e.2.2
        | tail _ e ih => exact ih.tail e.2.2
      exact strip path
    obtain ⟨strong,inside⟩ := rooted (B := B) (r := r) (good := good) (fun _ h => h.1) loop
    refine ⟨component R b,fun _ => 0,strong,?_,fun _ h => (lt_irrefl _ h).elim,?_⟩
    · exact ⟨fun _ => le_rfl,fun _ h => (lt_irrefl _ h).elim,fun _ => by simp⟩
    · exact Or.inl ⟨rfl,k,fun S h => (inside S h).2⟩
  · obtain ⟨w,b,t,nn,mass,_,hit,ne,eligible,mean,_⟩ := comp
    let R := Edge (fun S => feasible B r S ∧ WallPortfolio.visible B r S) (rate B r)
    have ht : component R b t := (eligible t hit).2.2.2
    have path : TransGen R b t := by
      cases ht.1 with
      | refl => exact (ne rfl).elim
      | tail p e => exact TransGen.tail'_iff.mpr ⟨_,p,e⟩
    obtain ⟨U,e,rest⟩ := TransGen.head'_iff.mp path
    have loop : TransGen R b b := TransGen.head'_iff.mpr ⟨U,e,rest.trans ht.2⟩
    have strong := (rooted (B := B) (r := r) (good := WallPortfolio.visible B r)
      (fun _ h => h) loop).1
    exact ⟨component R b,w,strong,⟨nn,fun S h => (eligible S h).1,mean⟩,
      fun S h => (eligible S h).2.2.2,Or.inr mass⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``raised,``positive_loop,``rooted,``witness] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
