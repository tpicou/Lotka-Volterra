import Maths.SixSpeciesClassification.Hybrid.Portfolio1435Covers
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! Soundness of the additional graph rules for point 1435. Every
listed species is genuinely gained, and each of the three short lists
of masks covers all six species. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace1435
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
  PortfolioPredecessor.Incoming base ∧ PortfolioPredecessor.For1435.Covers base

private def gains : List (Mask × Mask × Species) :=
  [(0,1,0),(0,3,0),(0,5,2),(0,7,2),(0,9,0),(0,11,0),(0,15,2),
   (0,17,0),(0,19,0),(0,21,0),(0,23,0),(0,25,0),(0,27,0),(0,29,2),
   (0,31,2),(0,33,0),(0,35,0),(0,37,2),(0,39,2),(0,40,5),(0,41,0),
   (0,42,5),(0,43,0),(0,44,2),(0,45,0),(0,46,5),(0,47,5),(0,48,5),
   (0,49,0),(0,52,2),(0,53,0),(0,55,2),(0,57,0),(0,59,0),(0,61,0),
   (0,62,2),(1,19,4),(1,37,2),(1,53,2),(2,17,0),(2,25,0),(2,27,0),
   (2,42,5),(2,48,5),(3,49,5),(3,53,5),(4,5,0),(4,7,0),(4,13,0),
   (4,15,0),(4,19,0),(4,20,4),(4,21,0),(4,22,4),(4,23,0),(4,29,0),
   (4,31,0),(4,32,5),(4,33,5),(4,34,5),(4,35,5),(4,36,5),(4,37,5),
   (4,38,5),(4,40,5),(4,42,5),(4,43,5),(4,44,5),(4,46,5),(4,47,5),
   (4,52,5),(4,55,5),(4,60,5),(4,61,0),(4,62,5),(6,20,4),(6,21,0),
   (6,52,5),(7,21,4),(7,37,5),(7,53,5),(8,25,0),(8,27,0),(8,49,0),
   (8,52,2),(10,25,0),(10,27,0),(10,49,0),(10,52,2),(11,14,2),(11,15,2),
   (11,29,2),(11,30,2),(11,31,2),(11,43,5),(11,46,2),(11,47,2),(11,52,2),
   (12,13,0),(12,15,0),(12,25,0),(12,27,0),(12,29,0),(12,31,0),(12,45,0),
   (12,47,0),(12,61,0),(14,15,0),(14,25,0),(14,27,0),(14,29,0),(14,31,0),
   (14,46,5),(14,47,0),(17,3,1),(17,4,2),(17,5,2),(17,7,2),(17,12,2),
   (17,13,2),(17,20,2),(17,21,2),(17,22,2),(17,23,2),(17,28,2),(17,29,2),
   (17,30,2),(17,31,2),(17,36,2),(17,37,2),(17,39,2),(17,40,5),(17,44,2),
   (17,45,2),(17,52,2),(17,53,2),(17,55,2),(17,56,5),(17,60,2),(17,61,2),
   (18,52,2),(19,4,2),(19,5,2),(19,6,2),(19,7,2),(19,20,2),(19,21,2),
   (19,22,2),(19,23,2),(19,28,2),(19,29,2),(19,30,2),(19,31,2),(19,36,2),
   (19,37,2),(19,39,2),(19,49,5),(19,52,2),(19,53,2),(19,54,2),(19,55,2),
   (19,57,5),(19,59,5),(19,60,2),(21,44,5),(21,52,5),(22,21,0),(23,52,5),
   (24,12,2),(24,13,2),(24,28,2),(24,30,2),(24,31,2),(24,44,2),(24,52,2),
   (24,60,2),(24,62,2),(25,12,2),(25,13,2),(25,28,2),(25,29,2),(25,30,2),
   (25,31,2),(25,41,5),(25,44,2),(25,45,2),(25,52,2),(25,54,2),(25,56,5),
   (25,60,2),(25,61,2),(26,28,2),(26,29,2),(26,30,2),(26,31,2),(26,52,2),
   (26,54,2),(26,60,2),(26,62,2),(27,28,2),(27,29,2),(27,30,2),(27,31,2),
   (27,52,2),(27,54,2),(27,60,2),(28,30,1),(29,31,1),(29,44,5),(29,60,5),
   (29,61,5),(34,21,0),(34,25,0),(35,46,2),(35,53,2),(36,25,0),(36,41,0),
   (36,43,0),(36,46,1),(36,49,0),(36,51,4),(36,52,4),(36,56,4),(36,57,0),
   (37,39,1),(37,51,4),(37,56,4),(37,57,4),(38,17,0),(38,21,0),(38,25,0),
   (38,51,0),(38,57,0),(40,43,0),(40,48,4),(40,52,4),(40,58,4),(41,49,4),
   (41,56,4),(42,43,0),(44,28,4),(44,29,4),(44,41,0),(44,43,0),(44,47,0),
   (44,52,4),(44,54,4),(44,56,4),(44,57,4),(44,61,4),(44,62,4),(45,24,4),
   (45,25,4),(45,28,4),(45,29,4),(45,48,4),(45,50,4),(45,51,4),(45,52,4),
   (45,54,4),(45,56,4),(45,57,4),(45,60,4),(45,61,4),(46,43,0),(46,47,0),
   (48,40,3),(49,40,3),(49,41,3),(49,44,2),(49,44,3),(49,52,2),(49,56,3),
   (50,25,3),(50,56,3),(50,58,3),(50,59,3),(50,62,3),(51,57,3),(51,59,3),
   (52,21,0),(52,41,0),(52,44,3),(52,49,0),(52,51,1),(52,57,0),(52,62,1),
   (53,23,1),(53,39,1),(53,51,1),(54,23,0),(54,35,0),(54,39,0),(54,51,0),
   (54,62,3),(57,44,2),(57,59,1),(57,61,2),(60,45,0),(60,54,1),(60,61,0),
   (60,62,1)]

private def targets : List Mask :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21,22,
   24,25,26,27,32,33,34,35,36,37,40,41,42,43,48,49,52,53]

private def spanning : List (List Mask) :=
  [[25,50,52],[40,49,50,52],[49,50,52,56]]

private def gainClause (p : Mask × Mask × Species) : List Literal :=
  [((Atom.edge p.1 p.2.1).code,false),((flag p.1 p.2.2 true).code,true)]

def extra : Clauses :=
  gains.map gainClause ++ (targets.map (fun s => Trace414.signedRule (.next s false)) ++
    spanning.map PortfolioPredecessor.For1435.cover)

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
    spanning.map PortfolioPredecessor.For1435.cover) (all_map gains gainClause ?_) ?_
  · rintro ⟨s,t,i⟩ mem
    have test := List.all_eq_true.mp gains_checked (s,t,i) mem
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
    by_cases e : base (Atom.edge s t).code
    · exact ⟨((flag s i true).code,true),by simp [gainClause],g.2.1.gain s t i test.1 test.2 e⟩
    · exact ⟨((Atom.edge s t).code,false),by simp [gainClause],e⟩
  · exact all_append _ _
      (all_map targets (fun s => Trace414.signedRule (.next s false)) (fun s _ => g.2.2.1 s))
      (all_map spanning PortfolioPredecessor.For1435.cover (fun ss h => g.2.2.2 ss (spanning_checked ss h)))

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
end Maths.SixSpeciesClassification.Hybrid.Trace1435
