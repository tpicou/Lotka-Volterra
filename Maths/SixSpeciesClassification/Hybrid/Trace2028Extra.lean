import Maths.SixSpeciesClassification.Hybrid.PortfolioCovers
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! Soundness of the additional graph rules for point 2028. Every
listed species is genuinely gained, and each of the three short lists
of masks covers all six species. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace2028
open Maths.Counterexample TraceBlocks
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWClauses (Atom flag)
open AveragedFamilyClauses (Literal holds)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev GraphRules (base : Nat → Prop) : Prop :=
  Trace414.GraphRules base ∧ PortfolioPredecessor.Strict base ∧
  PortfolioPredecessor.Incoming base ∧ PortfolioPredecessor.Covers base

private def gains : List (Mask × Mask × Species) :=
  [(0,23,1),(0,44,3),(0,56,3),(0,57,3),(1,23,1),(1,35,1),(2,47,5),(3,44,3),
   (3,47,5),(4,40,3),(4,44,3),(4,56,3),(5,40,3),(5,41,3),(5,44,3),(6,37,5),
   (6,40,3),(6,41,3),(6,44,3),(6,47,3),(6,48,5),(6,52,5),(6,56,3),(7,8,3),
   (7,9,3),(7,10,3),(7,11,3),(7,12,3),(7,13,3),(7,14,3),(7,29,3),(7,31,3),
   (7,36,5),(7,37,5),(7,40,3),(7,41,3),(7,42,3),(7,43,3),(7,44,3),(7,45,3),
   (7,47,3),(7,60,3),(9,14,1),(9,23,1),(9,44,5),(9,57,5),(10,12,2),(10,28,2),
   (10,44,5),(10,56,5),(10,57,5),(11,15,2),(11,41,5),(11,43,5),(11,44,5),(11,45,5),
   (11,46,5),(11,47,5),(11,57,5),(15,45,5),(16,22,1),(16,23,1),(16,38,1),(16,44,3),
   (16,50,1),(16,51,1),(16,56,3),(16,57,3),(17,23,1),(17,38,1),(17,44,3),(17,51,1),
   (17,57,3),(18,44,3),(18,56,3),(20,44,3),(20,56,3),(21,44,3),(22,36,5),(22,37,5),
   (22,44,3),(22,48,5),(22,50,5),(22,56,3),(23,29,3),(23,31,3),(23,44,3),(23,45,3),
   (24,23,1),(24,28,2),(25,23,1),(26,31,2),(27,57,5),(34,47,3),(35,47,3),(36,6,1),
   (36,7,1),(36,48,4),(36,50,4),(37,7,1),(37,35,1),(37,52,4),(37,53,4),(37,55,4),
   (38,44,3),(38,48,4),(38,50,4),(38,52,4),(38,53,4),(38,56,3),(39,44,3),(39,45,3),
   (39,46,3),(39,54,4),(39,55,4),(43,45,2),(44,6,1),(44,7,0),(44,10,1),(44,11,0),
   (44,14,1),(44,15,0),(44,15,1),(44,22,1),(44,38,1),(44,39,1),(44,41,0),(44,54,1),
   (44,56,4),(44,61,0),(45,43,1),(48,20,2),(48,36,2),(50,38,2),(50,52,2),(52,37,0),
   (52,50,1),(54,39,0),(54,55,0),(54,56,3),(56,27,1),(56,30,2),(56,39,2),(56,44,2),
   (56,45,2),(56,52,2),(56,54,2),(56,61,2),(57,27,1),(58,52,2),(60,26,1),(60,30,1)]

private def targets : List Mask :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,
   24,25,28,29,32,33,34,35,36,37,38,39,40,41,42,44,47,48,49,50,51,52,53,56,
   57,61]

private def spanning : List (List Mask) :=
  [[22,37,44],[37,38,44,48],[37,38,44,52]]

private def gainClause (p : Mask × Mask × Species) : List Literal :=
  [((Atom.edge p.1 p.2.1).code,false),((flag p.1 p.2.2 true).code,true)]

def extra : Clauses :=
  gains.map gainClause ++ (targets.map (fun s => Trace414.signedRule (.next s false)) ++
    spanning.map PortfolioPredecessor.cover)

private theorem gains_checked : gains.all (fun p =>
    resident p.2.1 p.2.2 && !(resident p.1 p.2.2)) = true := by decide +kernel

private theorem spanning_checked : ∀ ss ∈ spanning,
    ∀ i : Species, ∃ s ∈ ss, i ∈ maskFace s.val := by decide +kernel

private theorem all_map {α : Type} {v : Nat → Prop} (xs : List α)
    (f : α → List Literal) (live : ∀ x ∈ xs, ∃ l ∈ f x, holds v l) :
    All v (xs.map f) := by
  intro c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  exact live x hx

private theorem all_append {v : Nat → Prop} (xs ys : Clauses)
    (left : All v xs) (right : All v ys) : All v (xs ++ ys) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (left c) (right c)

theorem extra_sound {base : Nat → Prop} (g : GraphRules base) : All base extra := by
  refine all_append (gains.map gainClause) (targets.map (fun s => Trace414.signedRule (.next s false)) ++
    spanning.map PortfolioPredecessor.cover) (all_map gains gainClause ?_) ?_
  · rintro ⟨s,t,i⟩ mem
    have test := List.all_eq_true.mp gains_checked (s,t,i) mem
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
    by_cases e : base (Atom.edge s t).code
    · exact ⟨((flag s i true).code,true),by simp [gainClause],g.2.1.gain s t i test.1 test.2 e⟩
    · exact ⟨((Atom.edge s t).code,false),by simp [gainClause],e⟩
  · exact all_append _ _
      (all_map targets (fun s => Trace414.signedRule (.next s false)) (fun s _ => g.2.2.1 s))
      (all_map spanning PortfolioPredecessor.cover (fun ss h => g.2.2.2 ss (spanning_checked ss h)))

/-- Compare the literal lists row by row, including signs and order. -/
def matchExtra : Clauses → Clauses → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && matchExtra xs ys
  | _, _ => false

theorem checked_sound {v : Nat → Prop} {xs ys : Clauses}
    (h : matchExtra xs ys = true) (ok : All v ys) : All v xs := by
  induction xs generalizing ys with
  | nil =>
    intro c hc
    contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      simp only [matchExtra,Bool.and_eq_true,beq_iff_eq] at h
      intro c hc
      rcases List.mem_cons.mp hc with e|tail
      · exact ok c (List.mem_cons.mpr (.inl (e.trans h.1)))
      · exact ih (ys := ys) h.2 (fun d hd => ok d (List.mem_cons.mpr (.inr hd))) c tail

open Lean Elab Command in
run_cmd do
  for decl in #[``gains_checked,``spanning_checked,``extra_sound,``checked_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Trace2028
